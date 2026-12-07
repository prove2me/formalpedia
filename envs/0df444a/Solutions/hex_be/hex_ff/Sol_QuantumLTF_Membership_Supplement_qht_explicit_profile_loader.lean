-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_explicit_profile_loader
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T20:03:51.801341+00:00
-- url     : https://prove2.me/submissions/767a361a-94c2-40bf-8d69-6ae0f12e7923
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
import Theorems.hex_dc.hex_5a.Thm_QuantumLTF_Membership_Supplement_qht_centered_bucket_circuit
import Theorems.hex_63.hex_a6.Thm_QuantumLTF_Membership_Supplement_qht_bulk_signed_boolean_evaluator
import Theorems.hex_ee.hex_81.Thm_QuantumLTF_Membership_Supplement_qht_signed_mean_circuit
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Thm49Primitives Matrix Section5Verified.HermiteProposal
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem map_unitary {n m : ℕ} (e : Fin n ↪ Fin m) (f : Circuit gates12 n) :
    Circuit.unitary (f.map (Thm49Primitives.GateApp.mapWires e)) = embedOp f.unitary e := by
  induction f with
  | nil => simp [Circuit.unitary,embedOp_one]
  | cons g f ih =>
    simp only [List.map_cons,circuit_unitary_cons]
    rw [ih,embedOp_mul,embedOp_embedOp]
    rfl

private noncomputable def fillOn {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m)
    (x : Qubits n) (i : Fin m) : Bool :=
  if h : i ∈ Set.range e then x h.choose else y i

private theorem fillOn_inside {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m)
    (x : Qubits n) (j : Fin n) : fillOn e y x (e j) = x j := by
  classical
  unfold fillOn
  let h : e j ∈ Set.range e := ⟨j,rfl⟩
  rw [dif_pos h,e.injective h.choose_spec]

private theorem fillOn_outside {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m)
    (x : Qubits n) {i : Fin m} (h : i ∉ Set.range e) : fillOn e y x i = y i := by
  classical
  exact dif_neg h

private noncomputable def fillEmb {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m) :
    Qubits n ↪ Qubits m where
  toFun := fillOn e y
  inj' _ _ h := by
    funext j
    simpa only [fillOn_inside] using congrFun h (e j)

private theorem fillOn_range {n m : ℕ} (e : Fin n ↪ Fin m) (y z : Qubits m) :
    z ∈ Set.range (fillEmb e y) ↔ ∀ i ∉ Set.range e, y i = z i := by
  constructor
  · rintro ⟨x,rfl⟩ i hi
    exact (fillOn_outside e y x hi).symm
  · intro h
    refine ⟨z ∘ e, ?_⟩
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact fillOn_inside e y (z ∘ e) j
    · exact (fillOn_outside e y (z ∘ e) hi).trans (h i hi)

private theorem embed_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (U : Matrix (Qubits n) (Qubits n) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits m)) (y : Qubits m) :
    act (embedOp U e) ψ y = act U (WithLp.toLp 2 fun x => ψ (fillEmb e y x)) (y ∘ e) := by
  classical
  change (∑ z, embedOp U e y z * ψ z) = ∑ x, U (y ∘ e) x * ψ (fillEmb e y x)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (fillEmb e y)))]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    have H : ∀ i ∉ Set.range e, y i = fillEmb e y x i :=
      (fillOn_range e y _).mp ⟨x,rfl⟩
    have H' : (fillEmb e y x : Qubits m) ∘ e = x := funext (fillOn_inside e y x)
    rw [embedOp,Matrix.of_apply,if_pos H,H']
  · intro z _ h
    have H : z ∉ Set.range (fillEmb e y) := by simpa using h
    rw [embedOp,Matrix.of_apply,if_neg (mt (fillOn_range e y z).mpr H),zero_mul]

private theorem embed_preserves_outside {n m q : ℕ} (e : Fin n ↪ Fin m) (tag : Fin q ↪ Fin m)
    (h : ∀ i, tag i ∉ Set.range e) (C : Circuit gates12 n) (y z : Qubits m)
    (hbad : y ∘ tag ≠ z ∘ tag) :
    Circuit.unitary (C.map (Thm49Primitives.GateApp.mapWires e)) y z = 0 := by
  rw [map_unitary,embedOp,Matrix.of_apply]
  apply if_neg
  intro H
  exact hbad (funext fun j => H (tag j) (h j))

private theorem ket_coordinate {n : ℕ} (C : Circuit gates12 n) (y z : Qubits n) :
    act C.unitary (ket z) y = C.unitary y z := by
  classical
  change (∑ j, C.unitary y j * (ket z : EuclideanSpace ℂ _) j) = _
  simp [ket,mul_ite]

private theorem act_embed_ket {n m : ℕ} (e : Fin n ↪ Fin m) (C : Circuit gates12 n) (y z : Qubits m) :
    act (Circuit.unitary (C.map (Thm49Primitives.GateApp.mapWires e))) (ket z) y =
      if ∀ i ∉ Set.range e, y i = z i then act C.unitary (ket (z ∘ e)) (y ∘ e) else 0 := by
  rw [ket_coordinate, map_unitary, embedOp, Matrix.of_apply]
  simp only [ket_coordinate]

open QuantumLTF.Membership.Supplement

/-- Connect the data wires to the first block and the local work wires to the last. -/
private def bookend (n a b : ℕ) : Fin (n+b) ↪ Fin (n+(a+b)) :=
  ⟨Fin.addCases (Fin.castAdd (a+b)) (fun j => Fin.natAdd n (Fin.natAdd a j)),by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j H => ?_) (fun j H => ?_) j <;>
      simp only [Fin.addCases_left,Fin.addCases_right] at H
    · exact congrArg (Fin.castAdd b) (Fin.ext (congrArg (fun z : Fin (n+(a+b)) => z.val) H))
    · have h := congrArg Fin.val H
      simp only [Fin.val_castAdd,Fin.val_natAdd] at h
      omega
    · have h := congrArg Fin.val H
      simp only [Fin.val_castAdd,Fin.val_natAdd] at h
      omega
    · exact congrArg (Fin.natAdd n) (Fin.ext (by
        have h := congrArg Fin.val H
        simp only [Fin.val_natAdd] at h
        omega))⟩

private def front (n a b : ℕ) : Fin (n+a) ↪ Fin (n+(a+b)) :=
  ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin (n+(a+b)) => z.val) h)⟩

private def middle (n a b : ℕ) (j : Fin a) : Fin (n+(a+b)) :=
  Fin.natAdd n (j.castAdd b)

private def tail (n a b : ℕ) (j : Fin b) : Fin (n+(a+b)) :=
  Fin.natAdd n (Fin.natAdd a j)

@[simp] private theorem bookend_left (n a b : ℕ) (j : Fin n) :
    bookend n a b (Fin.castAdd b j) = Fin.castAdd (a+b) j := by
  change Fin.addCases (motive := fun _ => Fin (n+(a+b))) (Fin.castAdd (a+b))
    (fun t : Fin b => Fin.natAdd n (Fin.natAdd a t)) (Fin.castAdd b j) = _
  exact Fin.addCases_left ..

@[simp] private theorem bookend_right (n a b : ℕ) (j : Fin b) :
    bookend n a b (Fin.natAdd n j) = tail n a b j := by
  change Fin.addCases (motive := fun _ => Fin (n+(a+b))) (Fin.castAdd (a+b))
    (fun t : Fin b => Fin.natAdd n (Fin.natAdd a t)) (Fin.natAdd n j) = _
  exact Fin.addCases_right ..

private theorem bookend_outside (n a b : ℕ) (i : Fin (n+(a+b))) :
    i ∉ Set.range (bookend n a b) ↔ ∃ j, middle n a b j = i := by
  constructor
  · intro h
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i h
    · exact False.elim (hj ⟨j.castAdd b,bookend_left n a b j⟩)
    · refine Fin.addCases (fun t _ => ⟨t,rfl⟩) (fun t ht => ?_) j hj
      exact False.elim (ht ⟨Fin.natAdd n t,bookend_right n a b t⟩)
  · rintro ⟨j,rfl⟩ ⟨x,hx⟩
    refine Fin.addCases (fun t ht => ?_) (fun t ht => ?_) x hx
    · rw [bookend_left] at ht
      have hh := congrArg Fin.val ht
      simp only [Fin.val_castAdd,middle,Fin.val_natAdd] at hh
      omega
    · rw [bookend_right] at ht
      have hh := congrArg Fin.val ht
      simp only [tail,Fin.val_castAdd,middle,Fin.val_natAdd] at hh
      omega

private theorem front_outside (n a b : ℕ) (i : Fin (n+(a+b))) :
    i ∉ Set.range (front n a b) ↔ ∃ j, tail n a b j = i := by
  constructor
  · intro h
    have he : n+a ≤ i.val := by
      by_contra! hi
      exact h ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    exact ⟨⟨i.val-(n+a),by have := i.isLt; omega⟩,Fin.ext (by
      simp only [tail,Fin.val_natAdd]
      omega)⟩
  · rintro ⟨j,rfl⟩ ⟨u,hu⟩
    have h := congrArg Fin.val hu
    change u.val = (tail n a b j).val at h
    simp only [tail,Fin.val_natAdd] at h
    have := u.isLt
    omega

private theorem join_eq_if_blocks {n a b : ℕ} (x y : Qubits (n+(a+b)))
    (h₁ : x ∘ Fin.castAddEmb (a+b) = y ∘ Fin.castAddEmb (a+b))
    (h₂ : ∀ j, x (middle n a b j) = y (middle n a b j))
    (h₃ : ∀ j, x (tail n a b j) = y (tail n a b j)) : x = y := by
  funext i
  refine Fin.addCases (fun j => congrFun h₁ j) (fun j => ?_) i
  exact Fin.addCases h₂ h₃ j

private theorem front_tag_eq {n a b : ℕ} (x : Qubits (n+(a+b))) :
    (x ∘ front n a b) ∘ Fin.castAddEmb a = x ∘ Fin.castAddEmb (a+b) := rfl

private theorem bookend_tag_eq {n a b : ℕ} (x : Qubits (n+(a+b))) :
    (x ∘ bookend n a b) ∘ Fin.castAddEmb b = x ∘ Fin.castAddEmb (a+b) := by
  funext j
  simp [Function.comp_def,tail]

private theorem front_clean {n a b : ℕ} (x : Qubits n) :
    Fin.append x (fun _ : Fin (a+b) => false) ∘ front n a b =
      Fin.append x (fun _ : Fin a => false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact (Fin.append_left _ _ j).trans (Fin.append_left _ _ j).symm
  · change Fin.append x (fun _ : Fin (a+b) => false) (Fin.natAdd n (j.castAdd b)) = _
    simp

private theorem bookend_clean {n a b : ℕ} (x : Qubits n) :
    Fin.append x (fun _ : Fin (a+b) => false) ∘ bookend n a b =
      Fin.append x (fun _ : Fin b => false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Function.comp_def,tail]

private theorem bookend_middle_only {n a b : ℕ} (x y : Qubits (n+(a+b)))
    (h : ∀ i ∉ Set.range (bookend n a b), x i = y i) :
    ∀ j, x (middle n a b j) = y (middle n a b j) :=
  fun j => h _ ((bookend_outside _ _ _ _).mpr ⟨j,rfl⟩)

private theorem diagonal_loader_entry {n a b : ℕ}
    (U : Circuit gates12 (n+a)) (V : Circuit gates12 (n+b))
    (hV : ∀ x y : Qubits (n+b), x ∘ Fin.castAddEmb b ≠ y ∘ Fin.castAddEmb b →
        V.unitary x y = 0)
    (u v : Qubits n) :
    let U' := U.map (Thm49Primitives.GateApp.mapWires (front n a b))
    let V' := V.map (Thm49Primitives.GateApp.mapWires (bookend n a b))
    act (Circuit.unitary (U'++V')) (ket (Fin.append u (fun _ : Fin (a+b) => false)))
      (Fin.append v (fun _ : Fin (a+b) => false)) =
      (act V.unitary (ket (Fin.append v (fun _ : Fin b => false)))
          (Fin.append v (fun _ : Fin b => false))) *
      (act U.unitary (ket (Fin.append u (fun _ : Fin a => false)))
          (Fin.append v (fun _ : Fin a => false))) := by
  classical
  intro U' V'
  let x := Fin.append u (fun _ : Fin (a+b) => false)
  let y := Fin.append v (fun _ : Fin (a+b) => false)
  change act (Circuit.unitary (U'++V')) (ket x) y = _
  rw [circuit_unitary_append,act_mul]
  change (∑ z, (Circuit.unitary V') y z * act (Circuit.unitary U') (ket x) z) = _
  rw [Finset.sum_eq_single y]
  · have hf : ∀ i ∉ Set.range (front n a b), y i = x i := by
      intro i hi
      obtain ⟨j,rfl⟩ := (front_outside _ _ _ _).mp hi
      simp [tail,x,y]
    change (Circuit.unitary V') y y * act
      (Circuit.unitary (U.map (Thm49Primitives.GateApp.mapWires (front n a b)))) (ket x) y = _
    rw [act_embed_ket,if_pos hf,front_clean,front_clean]
    change Circuit.unitary (V.map (Thm49Primitives.GateApp.mapWires (bookend n a b))) y y * _ = _
    rw [map_unitary,embedOp,Matrix.of_apply,if_pos (fun _ _ => rfl),bookend_clean]
    rw [← ket_coordinate V]
  · intro z _ hzy
    change Circuit.unitary (V.map (Thm49Primitives.GateApp.mapWires (bookend n a b))) y z *
      act (Circuit.unitary (U.map (Thm49Primitives.GateApp.mapWires (front n a b)))) (ket x) z = 0
    rw [map_unitary,embedOp,Matrix.of_apply,act_embed_ket]
    split_ifs with hVout hUout hUout
    · have Hmid := bookend_middle_only y z hVout
      have Htail (j : Fin b) : y (tail n a b j) = z (tail n a b j) := by
        have h := hUout _ ((front_outside _ _ _ _).mpr ⟨j,rfl⟩)
        simpa [tail,x,y] using h.symm
      have Hneq : (y ∘ bookend n a b) ∘ Fin.castAddEmb b ≠
          (z ∘ bookend n a b) ∘ Fin.castAddEmb b := by
        rw [bookend_tag_eq,bookend_tag_eq]
        intro h
        exact hzy (join_eq_if_blocks y z h Hmid Htail).symm
      rw [hV _ _ Hneq,zero_mul]
    all_goals simp
  · simp

private def relabel {n m : ℕ} (h : n = m) (A : Circuit gates12 n) : Circuit gates12 m :=
  h ▸ A

@[simp] private theorem relabel_size {n m : ℕ} (h : n = m) (A : Circuit gates12 n) :
    (relabel h A).size = A.size := by subst m; rfl

private theorem relabel_entry {n m : ℕ} (h : n = m) (A : Circuit gates12 n)
    (x y : Qubits m) :
    (relabel h A).unitary x y = A.unitary (x ∘ Fin.cast h) (y ∘ Fin.cast h) := by
  subst m
  rfl

private theorem relabel_ket {n m : ℕ} (h : n = m) (A : Circuit gates12 n)
    (x y : Qubits m) :
    act (relabel h A).unitary (ket y) x =
      act A.unitary (ket (y ∘ Fin.cast h)) (x ∘ Fin.cast h) := by
  rw [ket_coordinate,ket_coordinate,relabel_entry]

private theorem glue_preserves {t n a b : ℕ} (e : Fin t ↪ Fin n)
    (U : Circuit gates12 (n+a)) (V : Circuit gates12 (n+b))
    (hU : ∀ x y : Qubits (n+a), x ∘ (e.trans (Fin.castAddEmb a)) ≠
       y ∘ (e.trans (Fin.castAddEmb a)) → U.unitary x y = 0)
    (hV : ∀ x y : Qubits (n+b), x ∘ Fin.castAddEmb b ≠ y ∘ Fin.castAddEmb b →
       V.unitary x y = 0)
    (x y : Qubits (n+(a+b)))
    (h : x ∘ (e.trans (Fin.castAddEmb (a+b))) ≠ y ∘ (e.trans (Fin.castAddEmb (a+b)))) :
    Circuit.unitary (U.map (Thm49Primitives.GateApp.mapWires (front n a b)) ++
      V.map (Thm49Primitives.GateApp.mapWires (bookend n a b))) x y = 0 := by
  classical
  rw [circuit_unitary_append,map_unitary,map_unitary,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases H : x ∘ (e.trans (Fin.castAddEmb (a+b))) = z ∘ (e.trans (Fin.castAddEmb (a+b)))
  · have H' : (z ∘ front n a b) ∘ (e.trans (Fin.castAddEmb a)) ≠
          (y ∘ front n a b) ∘ (e.trans (Fin.castAddEmb a)) := by
        intro hz
        exact h (H.trans hz)
    rw [show embedOp U.unitary (front n a b) z y = 0 by
      simp only [embedOp,Matrix.of_apply,hU _ _ H',ite_self],mul_zero]
  · have H' : (x ∘ bookend n a b) ∘ Fin.castAddEmb b ≠
          (z ∘ bookend n a b) ∘ Fin.castAddEmb b := by
        rw [bookend_tag_eq,bookend_tag_eq]
        intro hz
        exact H (congrArg (fun f : Qubits n => f ∘ e) hz)
    rw [show embedOp V.unitary (bookend n a b) x z = 0 by
      simp only [embedOp,Matrix.of_apply,hV _ _ H',ite_self],zero_mul]

private def bucketBits (q k : ℕ) : ℕ := (q+(k+1).log2)/2+2

private def bucketHalf (q k : ℕ) : ℕ := 2^(bucketBits q k-1)

private def inCenteredBucket (q k : ℕ) (z : Qubits q) : Prop :=
  2^(q-1) ≤ bitsValue z+bucketHalf q k ∧ bitsValue z < 2^(q-1)+bucketHalf q k

private theorem bucket_size (q k : ℕ) (hq : 4 ≤ q) (hk : k+1 ≤ 2^(q-4)) :
    2 ≤ bucketBits q k ∧ bucketBits q k ≤ q := by
  have H := Nat.pow_log_le_self 2 (show k+1 ≠ 0 by omega)
  rw [← Nat.log2_eq_log_two] at H
  have H' := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (H.trans hk)
  unfold bucketBits
  omega

private theorem bucket_radius (q k : ℕ) :
    let h := (bucketHalf q k : ℝ)
    let Δ := gridSpacing (2^q)
    (9/5)*Real.sqrt (bulkLambda k) ≤ h*Δ ∧
      (h*Δ)^2 ≤ 16*Real.pi*((k:ℝ)+1) := by
  intro h Δ
  let l := (k+1).log2
  let M := (2:ℝ)^q
  have hm : 0 < M := by dsimp [M]; positivity
  have hD : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hh : 0 < h := by unfold h bucketHalf; positivity
  have hn : (0:ℝ) ≤ k := by positivity
  have Hlog : (2:ℝ)^l ≤ (k:ℝ)+1 := by
    have H := Nat.pow_log_le_self 2 (show k+1 ≠ 0 by omega)
    rw [← Nat.log2_eq_log_two] at H
    exact_mod_cast H
  have Hlog' : (k:ℝ)+1 ≤ 2*(2:ℝ)^l := by
    have H := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le
    rw [← Nat.log2_eq_log_two,pow_succ,mul_comm] at H
    exact_mod_cast H
  have hw₁ : q+l+1 ≤ 2*(bucketBits q k-1) := by unfold bucketBits l; omega
  have hw₂ : 2*(bucketBits q k-1) ≤ q+l+2 := by unfold bucketBits l; omega
  have hsq : h^2 = (2:ℝ)^(2*(bucketBits q k-1)) := by
    unfold h bucketHalf
    push_cast
    rw [← pow_mul,mul_comm]
  have hΔsq : Δ^2 = 4*Real.pi/M := by
    unfold Δ gridSpacing M
    push_cast
    rw [Real.sq_sqrt (by positivity)]
  have h₁ : M*(2:ℝ)^l*2 ≤ h^2 := by
    rw [hsq,← pow_add,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hw₁
  have h₂ : h^2 ≤ M*(2:ℝ)^l*4 := by
    rw [hsq,← pow_add,show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hw₂
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by unfold bulkLambda; positivity),hΔsq]
    have Hl := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 4*Real.pi/M by positivity)
    have hE : M*(2:ℝ)^l*2*(4*Real.pi/M) = (8*Real.pi)*(2:ℝ)^l := by field_simp [hm.ne']; ring
    rw [hE] at Hl
    have HE := mul_le_mul_of_nonneg_left Hlog' (show 0 ≤ 4*Real.pi by positivity)
    have HP : (81/25:ℝ)*bulkLambda k ≤ 4*Real.pi*((k:ℝ)+1) := by
      unfold bulkLambda
      nlinarith [Real.pi_gt_three,mul_nonneg (show 0 ≤ Real.pi-3 by linarith [Real.pi_gt_three]) hn]
    norm_num
    exact HP.trans (HE.trans (by convert Hl using 1 <;> ring))
  · rw [mul_pow,hΔsq]
    have Hu := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 4*Real.pi/M by positivity)
    have E : M*(2:ℝ)^l*4*(4*Real.pi/M) = (16*Real.pi)*(2:ℝ)^l := by field_simp [hm.ne']; ring
    rw [E] at Hu
    exact Hu.trans (mul_le_mul_of_nonneg_left Hlog (by positivity))

private theorem bucket_covers_profile (q k K : ℕ) (z : Qubits q) (hz : ¬inCenteredBucket q k z) :
    bulkProfile K k (scalarGrid z) = 0 := by
  let h := (bucketHalf q k:ℝ)
  let Δ := gridSpacing (2^q)
  let j := (bitsValue z:ℝ)
  let m := ((2^(q-1):ℕ):ℝ)
  have d : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have H : h ≤ |j-m| := by
    by_cases H₀ : 2^(q-1) ≤ bitsValue z + bucketHalf q k
    · have h₁ : 2^(q-1)+bucketHalf q k ≤ bitsValue z :=
        le_of_not_gt (fun h => hz ⟨H₀,h⟩)
      have H' : m+h ≤ j := by dsimp [m,h,j]; exact_mod_cast h₁
      exact (by linarith : h ≤ j-m).trans (le_abs_self _)
    · have H' : j+h ≤ m := by
        dsimp [m,h,j]
        exact_mod_cast (show bitsValue z+bucketHalf q k ≤ 2^(q-1) by omega)
      exact (by linarith : h ≤ -(j-m)).trans (neg_le_abs _)
  have E : scalarGrid z = (j-m)*Δ := by
    unfold scalarGrid Δ gridSpacing j m
    push_cast
    rfl
  have H' : (9/5)*Real.sqrt (bulkLambda k) ≤ |scalarGrid z| := by
    rw [E,abs_mul,abs_of_pos d]
    exact (bucket_radius q k).1.trans (mul_le_mul_of_nonneg_right H d.le)
  unfold bulkProfile bulkWindow cutoff
  have hP : ramp ((scalarGrid z^2-((8/5)*Real.sqrt (bulkLambda k))^2)/
    (((9/5)*Real.sqrt (bulkLambda k))^2-((8/5)*Real.sqrt (bulkLambda k))^2)) = 1 := by
    have hr : 0 < Real.sqrt (bulkLambda k) := Real.sqrt_pos.mpr (by unfold bulkLambda; positivity)
    have Hsq := pow_le_pow_left₀ (show 0 ≤ (9/5)*Real.sqrt (bulkLambda k) by positivity) H' 2
    rw [sq_abs] at Hsq
    have H₁ : ((8/5)*Real.sqrt (bulkLambda k))^2 < ((9/5)*Real.sqrt (bulkLambda k))^2 := by
      gcongr <;> norm_num
    have u : 1 ≤ (scalarGrid z^2-((8/5)*Real.sqrt (bulkLambda k))^2)/
        (((9/5)*Real.sqrt (bulkLambda k))^2-((8/5)*Real.sqrt (bulkLambda k))^2) := by
      apply (le_div_iff₀ (sub_pos.mpr H₁)).mpr
      linarith
    have E (x : ℝ) (hx : 1 ≤ x) : ramp x = 1 := by
      simp only [ramp,posPow,if_pos (show 0 ≤ x by linarith),if_pos (show 0 ≤ x-1 by linarith)]
      ring
    exact E _ u
  rw [hP,sub_self,zero_mul]


private instance (q k : ℕ) (z : Qubits q) : Decidable (inCenteredBucket q k z) := by
  unfold inCenteredBucket
  infer_instance

private theorem bucket_card_le (q k : ℕ) :
    (Finset.univ.filter (inCenteredBucket q k)).card ≤ 2^bucketBits q k := by
  classical
  let S := Finset.univ.filter (inCenteredBucket q k)
  let c : ℕ := 2^(q-1)
  let h := bucketHalf q k
  let J := Finset.Ico (c-h) (c+h)
  have f_in (z : Qubits q) (hz : z ∈ S) : bitsValue z ∈ J := by
    have H := (Finset.mem_filter.mp hz).2
    exact Finset.mem_Ico.mpr ⟨by dsimp [c,h]; unfold inCenteredBucket at H; omega,H.2⟩
  have H := Finset.card_le_card_of_injOn bitsValue f_in (by
    intro x _ y _ hxy
    apply (bitsEquivFin q).injective
    apply Fin.ext
    simpa [bitsEquivFin_apply,bitsValue,bitsToNat] using hxy)
  apply H.trans
  rw [Nat.card_Ico]
  unfold J c h at *
  have E : 2^bucketBits q k = 2*bucketHalf q k := by
    unfold bucketHalf
    conv_lhs => rw [show bucketBits q k = (bucketBits q k-1)+1 by unfold bucketBits; omega]
    rw [pow_succ,mul_comm]
  rw [E]
  omega

private theorem bucket_error (q k K : ℕ) (γ ε : ℝ) (hε : 0 ≤ ε)
    (v : Qubits q → ℂ)
    (hv : ∀ z, inCenteredBucket q k z →
       ‖v z - ((Real.sqrt (((2:ℝ)^bucketBits q k)*gridSpacing (2^q))*
        (γ*bulkProfile K k (scalarGrid z)):ℝ):ℂ)‖ ≤ ε) :
    ‖(WithLp.toLp 2 (fun z : Qubits q => if inCenteredBucket q k z then
        v z*(Real.sqrt ((2:ℝ)^bucketBits q k):ℂ)⁻¹ else 0)) -
      WithLp.toLp 2 (fun z : Qubits q => ((Real.sqrt (gridSpacing (2^q))*
        (γ*bulkProfile K k (scalarGrid z)):ℝ):ℂ))‖ ≤ ε := by
  classical
  let L : ℝ := (2:ℝ)^bucketBits q k
  let hL : 0 < L := by unfold L; positivity
  let R : ℝ := Real.sqrt L
  let P (z : Qubits q) : ℝ := γ*bulkProfile K k (scalarGrid z)
  have d : 0 ≤ gridSpacing (2^q) := Real.sqrt_nonneg _
  have hR : 0 < R := Real.sqrt_pos.mpr hL
  have hs : R^2 = L := Real.sq_sqrt hL.le
  let err : EuclideanSpace ℂ (Qubits q) := WithLp.toLp 2 (fun z : Qubits q =>
    if inCenteredBucket q k z then v z*(R:ℂ)⁻¹ else 0) -
    WithLp.toLp 2 (fun z : Qubits q => ((Real.sqrt (gridSpacing (2^q))*P z:ℝ):ℂ))
  change ‖err‖ ≤ ε
  have hcoord (z : Qubits q) :
      ‖err z‖^2 ≤ if inCenteredBucket q k z then ε^2/L else 0 := by
    by_cases hz : inCenteredBucket q k z
    · have h := hv z hz
      change ‖v z - ((Real.sqrt (L*gridSpacing (2^q))*P z:ℝ):ℂ)‖ ≤ ε at h
      rw [Real.sqrt_mul hL.le] at h
      have E : err z = (v z - ((R*Real.sqrt (gridSpacing (2^q))*P z:ℝ):ℂ))*(R:ℂ)⁻¹ := by
        change (if inCenteredBucket q k z then v z*(R:ℂ)⁻¹ else 0) -
            ((Real.sqrt (gridSpacing (2^q))*P z:ℝ):ℂ) = _
        rw [if_pos hz]
        push_cast
        field_simp [show (R:ℂ) ≠ 0 by exact_mod_cast hR.ne']
        <;> ring
      rw [if_pos hz,E,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
      rw [mul_pow,inv_pow,hs,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)
    · rw [if_neg hz]
      have h := bucket_covers_profile q k K z hz
      change ‖(if inCenteredBucket q k z then v z*(R:ℂ)⁻¹ else 0) -
          ((Real.sqrt (gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z)):ℝ):ℂ)‖^2 ≤ 0
      simp [hz,h]
  apply (sq_le_sq₀ (norm_nonneg _) hε).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ z : Qubits q, if inCenteredBucket q k z then ε^2/L else 0 :=
      Finset.sum_le_sum (fun z _ => hcoord z)
    _ = ((Finset.univ.filter (inCenteredBucket q k)).card:ℝ)*(ε^2/L) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ L*(ε^2/L) := mul_le_mul_of_nonneg_right
      (by unfold L; exact_mod_cast bucket_card_le q k) (by positivity)
    _ = _ := by field_simp [hL.ne']

private theorem loader_grid (D q : ℕ) (δ : ℝ) (hD : 2 ≤ D) (hδ : 0 < δ)
    (hδ₁ : δ < 1/2) (h : 16*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q) :
    16*D ≤ 2^q ∧ (2:ℝ)⁻¹^q ≤ δ := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have he : (1:ℝ) ≤ 1/δ := (one_le_div hδ).mpr (by linarith)
  have hD' : (D:ℝ) ≤ (D:ℝ)^(9/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one (D:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  have he' : (1/δ:ℝ) ≤ (1/δ)^(13/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one (1/δ:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le he (by norm_num)
  constructor
  · have hh : (16:ℝ)*D ≤ (2:ℝ)^q := (calc
      (16:ℝ)*D = 16*D*1 := by ring
      _ ≤ _ := mul_le_mul (by gcongr) (he.trans he') (by norm_num) (by positivity)
      _ ≤ _ := h)
    exact_mod_cast hh
  · have hh : (1/δ:ℝ) ≤ (2:ℝ)^q := calc
      (1/δ:ℝ) = 1*(1/δ) := by ring
      _ ≤ _ := mul_le_mul (by nlinarith [hd,hD']) he' (by positivity) (by positivity)
      _ ≤ _ := h
    rw [inv_pow]
    simpa only [one_div] using (one_div_le hδ (show 0 < (2:ℝ)^q by positivity)).mp hh

private theorem append_zero_word (l r : ℕ) :
    Fin.append (fun _ : Fin l => false) (fun _ : Fin r => false) =
       (fun _ : Fin (l+r) => false) := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

theorem solution :
    ∀ (K : ℕ) (B η : ℝ), 0 < B → 0 < η →
      (∀ k x, |bulkProfile K k x| ≤ B/Real.sqrt (Real.sqrt (bulkLambda k))) →
      ∃ γ G C : ℝ, 0 < γ ∧ 0 < G ∧ 0 < C ∧
        ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
        ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
          G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
          ∃ (a : ℕ) (A : Circuit gates12 (q+(q+a))),
            qhtPreservesTag A ∧ ((A.size+2*q+a+1 : ℕ):ℝ) ≤ C*Real.log ((2:ℝ)^q)^3 ∧
            ∀ k : Fin D, ‖qhtGoodSamples A k‖ ≤ 1 ∧
              ‖qhtGoodSamples A k - (WithLp.toLp 2 fun z : Qubits q =>
                ((Real.sqrt (gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z)) : ℝ) : ℂ))‖ ≤ γ*η*δ := by
  intro K B η hB hη hSup
  let γ : ℝ := 1/(10*B)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨cb,hBucket⟩ := qht_centered_bucket_circuit
  obtain ⟨cn,hNumeric⟩ := qht_bulk_signed_boolean_evaluator K B η γ hB hη hγ le_rfl hSup
  let C₀ : ℕ := cb+33*cn+4
  let Cfin : ℝ := 8*C₀/(Real.log 2)^3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨γ,16,Cfin,hγ,by norm_num,by dsimp [Cfin,C₀]; positivity,?_⟩
  intro D q hD hDq δ hδ hδ₁ _ hGrid
  obtain ⟨hLarge,hTol⟩ := loader_grid D q δ hD hδ hδ₁ hGrid
  have hq : 4 ≤ q := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show q ≤ 3 by omega)
    norm_num at hh
    omega
  have hL : D ≤ 2^(q-4) := by
    have h : 2^q = 16*2^(q-4) := by
      conv_lhs => rw [show q = 4+(q-4) by omega]
      rw [pow_add]
      rfl
    omega
  have hBits (k : Fin D) : 2 ≤ bucketBits q k ∧ bucketBits q k ≤ q :=
    bucket_size q k hq (by have := k.isLt; omega)
  obtain ⟨a,U,hUs,hUt,hU⟩ := hBucket q D hBits hDq
  obtain ⟨b,P,hP,hPs,hPval⟩ := hNumeric D q hD hLarge δ hTol hδ₁
  obtain ⟨V,hVs,hVt,hV⟩ := qht_signed_mean_circuit P hP
  let n := q+q
  let r := b+P.size
  let ee : Fin q ↪ Fin n := Fin.castAddEmb q
  let hu : q+(q+a) = n+a := (Nat.add_assoc ..).symm
  let hv : ((n+b)+P.size) = n+r := Nat.add_assoc ..
  let ha : n+(a+r) = q+(q+(a+r)) := Nat.add_assoc ..
  let U₀ := relabel hu U
  let V₀ := relabel hv V
  let A₀ : Circuit gates12 (n+(a+r)) :=
    U₀.map (Thm49Primitives.GateApp.mapWires (front n a r)) ++
    V₀.map (Thm49Primitives.GateApp.mapWires (bookend n a r))
  let A := relabel ha A₀
  have hU₀t (x y : Qubits (n+a))
      (h : x ∘ (ee.trans (Fin.castAddEmb a)) ≠ y ∘ (ee.trans (Fin.castAddEmb a))) :
      U₀.unitary x y = 0 := by
    rw [relabel_entry]
    exact hUt _ _ h
  have hV₀t (x y : Qubits (n+r)) (h : x ∘ Fin.castAddEmb r ≠ y ∘ Fin.castAddEmb r) :
      V₀.unitary x y = 0 := by
    rw [relabel_entry]
    exact hVt _ _ h
  have hA : qhtPreservesTag A := by
    intro x y h
    rw [relabel_entry]
    exact glue_preserves ee U₀ V₀ hU₀t hV₀t _ _ h
  refine ⟨a+r,A,hA,?_,?_⟩
  · have hs : A.size = U.size+V.size := by
      dsimp only [A]
      rw [relabel_size]
      have H : A₀.size = U₀.size+V₀.size := by simp [A₀,Circuit.size]
      exact H.trans (congrArg₂ Nat.add (relabel_size hu U) (relabel_size hv V))
    have hq1 : 1 ≤ q := by omega
    have hPow₁ : q+1 ≤ (q+1)^3 := by nlinarith
    have hPow₂ : (q+1)^2 ≤ (q+1)^3 := by nlinarith
    have hVbound : V.size+r ≤ (33*cn+1)*(q+1)^3 := by
      have hh : V.size+r ≤ 33*(b+P.size)+1 := by dsimp [r]; omega
      exact hh.trans (by
        calc
          _ ≤ 33*(cn*(q+1)^3)+1 := by omega
          _ ≤ _ := by nlinarith)
    have hUbound : U.size+a ≤ cb*(q+1)^3 := hUs.trans (Nat.mul_le_mul_left _ hPow₂)
    have hExtra : 2*q+1 ≤ 3*(q+1)^3 := by omega
    have htot : A.size+2*q+(a+r)+1 ≤ C₀*(q+1)^3 := by
      rw [hs]
      unfold C₀
      calc
        _ = (U.size+a)+(V.size+r)+(2*q+1) := by omega
        _ ≤ cb*(q+1)^3+(33*cn+1)*(q+1)^3+3*(q+1)^3 :=
          Nat.add_le_add (Nat.add_le_add hUbound hVbound) hExtra
        _ = _ := by ring
    have htot' : ((A.size+2*q+(a+r)+1:ℕ):ℝ) ≤ C₀*((q:ℝ)+1)^3 := by exact_mod_cast htot
    have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq1
    have htc : ((q:ℝ)+1)^3 ≤ (2*(q:ℝ))^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    refine htot'.trans ?_
    calc
      _ ≤ C₀*(2*(q:ℝ))^3 := by gcongr
      _ = Cfin*Real.log ((2:ℝ)^q)^3 := by
        rw [Real.log_pow]
        unfold Cfin
        field_simp [hlog2.ne']
        <;> ring
  · intro k
    let amp (z : Qubits q) : ℂ := (((2:ℝ)^b:ℝ):ℂ)⁻¹*(∑ t : Qubits b,
        if P.eval (Fin.append (Fin.append (natToBits q k) z) t) 0 then (-1:ℂ) else 1)
    have hAmp (z : Qubits q) (hz : inCenteredBucket q k z) :
        ‖amp z - ((Real.sqrt (((2:ℝ)^bucketBits q k)*gridSpacing (2^q))*
          (γ*bulkProfile K k (scalarGrid z)):ℝ):ℂ)‖ ≤ γ*η*δ := hPval k z hz
    have hGood (z : Qubits q) :
        qhtGoodSamples A k z = if inCenteredBucket q k z then
          amp z*(Real.sqrt ((2:ℝ)^bucketBits q k):ℂ)⁻¹ else 0 := by
      classical
      let x : Qubits n := Fin.append (natToBits q k) (fun _ : Fin q => false)
      let y : Qubits n := Fin.append (natToBits q k) z
      have eU (t : Qubits q) (s : ℕ) :
          Fin.append (Fin.append (natToBits q k) t) (fun _ : Fin s => false) =
            Fin.append (natToBits q k) (Fin.append t (fun _ : Fin s => false)) ∘
              Fin.cast (Nat.add_assoc q q s) := Fin.append_assoc .. 
      have eV (v : Qubits n) :
          Fin.append v (fun _ : Fin r => false) ∘ Fin.cast hv =
            Fin.append (Fin.append v (fun _ : Fin b => false)) (fun _ : Fin P.size => false) := by
        rw [Fin.append_assoc,append_zero_word]
      have eV' : act V₀.unitary (ket (Fin.append y (fun _ : Fin r => false)))
                    (Fin.append y (fun _ : Fin r => false)) = amp z := by
        rw [relabel_ket,eV]
        exact hV y
      have eU' : act U₀.unitary (ket (Fin.append x (fun _ : Fin a => false)))
                    (Fin.append y (fun _ : Fin a => false)) =
            if inCenteredBucket q k z then (Real.sqrt ((2:ℝ)^bucketBits q k):ℂ)⁻¹ else 0 := by
        rw [relabel_ket]
        have eCast (t : Qubits q) :
            (Fin.append (Fin.append (natToBits q k) t) (fun _ : Fin a => false)) ∘ Fin.cast hu =
              Fin.append (natToBits q k) (Fin.append t (fun _ : Fin a => false)) := by
          rw [eU]
          rfl
        change act U.unitary (ket ((Fin.append x (fun _ : Fin a => false)) ∘ Fin.cast hu))
          ((Fin.append y (fun _ : Fin a => false)) ∘ Fin.cast hu) = _
        have hxU : (Fin.append x (fun _ : Fin a => false)) ∘ Fin.cast hu =
            Fin.append (natToBits q k) (fun _ : Fin (q+a) => false) := by
          exact (eCast (fun _ => false)).trans (congrArg (Fin.append (natToBits q k)) (append_zero_word q a))
        rw [hxU,eCast]
        change act U.unitary (qhtTagInput q a k) _ = _
        rw [hU k]
        apply if_congr _ rfl rfl
        constructor
        · rintro ⟨t,ht,ht'⟩
          have hzt : z = t := by
            funext j
            have hh := congrFun ht (Fin.natAdd q (j.castAdd a))
            simpa using hh
          simpa [inCenteredBucket,bucketHalf,bucketBits,hzt] using ht'
        · intro hz
          exact ⟨z,rfl,hz⟩
      change act A.unitary (ket (Fin.append (natToBits q k) (fun _ : Fin (q+(a+r)) => false)))
        (Fin.append (natToBits q k) (Fin.append z (fun _ : Fin (a+r) => false))) = _
      rw [relabel_ket,← eU]
      have hInput : (Fin.append (natToBits q k) (fun _ : Fin (q+(a+r)) => false)) ∘ Fin.cast ha =
          Fin.append x (fun _ : Fin (a+r) => false) := by
        rw [eU,append_zero_word]
      rw [hInput]
      change act A₀.unitary (ket (Fin.append x (fun _ : Fin (a+r) => false)))
        (Fin.append y (fun _ : Fin (a+r) => false)) = _
      rw [diagonal_loader_entry U₀ V₀ hV₀t,eV',eU']
      split_ifs <;> simp
    constructor
    · let E : Qubits q ↪ Qubits (q+(q+(a+r))) :=
        ⟨fun z => Fin.append (natToBits q k) (Fin.append z (fun _ : Fin (a+r) => false)),
         fun _ _ h => funext (fun j => by
          simpa using congrFun h (Fin.natAdd q (j.castAdd (a+r))))⟩
      let X := act A.unitary (qhtTagInput q (a+r) k)
      have hX : ‖X‖ = 1 := by
        unfold X qhtTagInput
        rw [act_norm_of_mem_unitaryGroup (circuit_unitary_mem_unitaryGroup A)]
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [EuclideanSpace.norm_sq_eq]
        simp [ket,Pi.single_apply,apply_ite]
      have hSq : ‖qhtGoodSamples A k‖^2 ≤ ‖X‖^2 := by
        rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
        change (∑ z, ‖X (E z)‖^2) ≤ _
        rw [← Finset.sum_map (Finset.univ : Finset (Qubits q)) E (fun j => ‖X j‖^2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq).trans_eq hX
    · have hVec : qhtGoodSamples A k =
          WithLp.toLp 2 (fun z : Qubits q => if inCenteredBucket q k z then
            amp z*(Real.sqrt ((2:ℝ)^bucketBits q k):ℂ)⁻¹ else 0) := by
        ext z
        exact hGood z
      rw [hVec]
      exact bucket_error q k K γ (γ*η*δ) (by positivity) amp hAmp
