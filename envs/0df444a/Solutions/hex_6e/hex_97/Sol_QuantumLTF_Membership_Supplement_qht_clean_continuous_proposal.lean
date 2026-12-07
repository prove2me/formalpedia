-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_clean_continuous_proposal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T19:40:16.888128+00:00
-- url     : https://prove2.me/submissions/cc9eee14-d0a2-4f64-84e4-378c586a80f5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7f.hex_d4.Thm_QuantumLTF_Membership_Supplement_qht_bulk_profile_properties
import Theorems.hex_be.hex_ff.Thm_QuantumLTF_Membership_Supplement_qht_explicit_profile_loader
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

open QAlgorithms QuantumLTF.Membership Thm49Primitives Matrix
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

private noncomputable def scaleRotation (t : ℝ) : Matrix Bool Bool ℂ :=
  fun i j => if i = j then t else if j then -(Real.sqrt (1-t^2):ℂ) else (Real.sqrt (1-t^2):ℂ)

private theorem scaleRotation_unitary (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    scaleRotation t ∈ Matrix.unitaryGroup Bool ℂ := by
  classical
  apply Matrix.mem_unitaryGroup_iff.mpr
  have H : (Real.sqrt (1-t^2))^2 = 1-t^2 := Real.sq_sqrt (by nlinarith)
  have E : ((Real.sqrt (1-t^2):ℝ):ℂ)^2 = (1:ℂ)-(t:ℂ)^2 := by exact_mod_cast H
  have E' : ((Real.sqrt (1-t^2):ℝ):ℂ)*((Real.sqrt (1-t^2):ℝ):ℂ) = (1:ℂ)-(t:ℂ)*(t:ℂ) := by
    simpa only [pow_two] using E
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,Matrix.conjTranspose_apply,scaleRotation,Matrix.one_apply,Fintype.sum_bool,Complex.conj_ofReal]
  all_goals (try rw [E']) <;> ring

private def appendWorkOne (q a : ℕ) : Fin (q+(q+a)) ↪ Fin (q+(q+(a+1))) :=
  ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin (q+(q+(a+1))) => z.val) h)⟩

private def workOne (q a : ℕ) : Fin (q+(q+(a+1))) := ⟨q+(q+a),by omega⟩

private theorem scale_entry (q a : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (A : Circuit gates12 (q+(q+a))) (hA : qhtPreservesTag A) :
    ∃ B : Circuit gates12 (q+(q+(a+1))), B.size = A.size+1 ∧ qhtPreservesTag B ∧
      ∀ k : ℕ, qhtGoodSamples B k = (t:ℂ) • qhtGoodSamples A k := by
  classical
  let e := appendWorkOne q a
  let j := workOne q a
  let Rot : Circuit gates12 (q+(q+(a+1))) := [gate1App (scaleRotation t) (scaleRotation_unitary t ht ht₁) j]
  let F : Circuit gates12 (q+(q+(a+1))) := A.map (Thm49Primitives.GateApp.mapWires e)
  let B : Circuit gates12 (q+(q+(a+1))) := F++Rot
  have E : ∀ i : Fin (q+(q+(a+1))), i ∉ Set.range e ↔ i = j := by
    intro i
    have hi := i.isLt
    constructor
    · intro H
      apply Fin.ext
      change i.val = q+(q+a)
      by_contra! h
      apply H
      refine ⟨⟨i.val,by omega⟩,Fin.ext rfl⟩
    · intro h
      rintro ⟨l,H⟩
      have hh := congrArg Fin.val (H.trans h)
      change l.val = q+(q+a) at hh
      have := l.isLt
      omega
  have Htag : qhtPreservesTag F := by
    intro y z h
    rw [show F.unitary = embedOp A.unitary e from map_unitary _ _ ,embedOp,Matrix.of_apply]
    split_ifs with h'
    · apply hA
      intro H
      apply h
      funext i
      exact congrFun H i
    · rfl
  have Rentry (y z : Qubits (q+(q+(a+1)))) :
      Rot.unitary y z = if ∀ a, a ≠ j → y a = z a then scaleRotation t (y j) (z j) else 0 := by
    unfold Rot
    rw [circuit_unitary_cons,circuit_unitary_nil,one_mul]
    exact embedOp_gate1App_entry _ _ _ _ _
  have Rtag : qhtPreservesTag Rot := by
    intro y z h
    rw [Rentry,if_neg]
    intro H
    apply h
    funext l
    apply H
    intro hc
    have hc' := congrArg Fin.val hc
    change l.val = q+(q+a) at hc'
    have := l.isLt
    omega
  have Btag : qhtPreservesTag B := by
    intro y z h
    rw [show B = F++Rot from rfl,circuit_unitary_append,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases H : y ∘ Fin.castAddEmb (q+(a+1)) = x ∘ Fin.castAddEmb (q+(a+1))
    · rw [Htag _ _ (fun h' => h (H.trans h')),mul_zero]
    · rw [Rtag _ _ H,zero_mul]
  refine ⟨B,by simp [B,F,Rot,Circuit.size],Btag,?_⟩
  intro k
  ext x
  let u := Fin.append (natToBits q k) (fun _ : Fin (q+(a+1)) => false)
  let y := Fin.append (natToBits q k) (Fin.append x (fun _ : Fin (a+1) => false))
  have ho : y j = false ∧ u j = false := by
    have H : j = Fin.natAdd q (Fin.natAdd q ⟨a,by omega⟩) := by
      apply Fin.ext
      rfl
    unfold y u
    rw [H]
    simp only [Fin.append_right,and_self]
  have hue : u ∘ e = Fin.append (natToBits q k) (fun _ : Fin (q+a) => false) := by
    funext z
    refine Fin.addCases (fun l => ?_) (fun l => ?_) z
    · change Fin.append (natToBits q k) (fun _ : Fin (q+(a+1)) => false) (l.castAdd (q+(a+1))) = _
      simp [Fin.append_left]
    · change Fin.append (natToBits q k) (fun _ : Fin (q+(a+1)) => false)
        (Fin.natAdd q (l.castAdd 1)) = _
      simp [Fin.append_right]
  have hye : y ∘ e = Fin.append (natToBits q k) (Fin.append x (fun _ : Fin a => false)) := by
    funext z
    refine Fin.addCases (fun l => ?_) (fun l => ?_) z
    · change Fin.append (natToBits q k) (Fin.append x (fun _ : Fin (a+1) => false)) (l.castAdd (q+(a+1))) = _
      simp [Fin.append_left]
    · refine Fin.addCases (fun f => ?_) (fun f => ?_) l
      · change Fin.append (natToBits q k) (Fin.append x (fun _ : Fin (a+1) => false))
          (Fin.natAdd q (f.castAdd (a+1))) = _
        simp [Fin.append_left,Fin.append_right]
      · change Fin.append (natToBits q k) (Fin.append x (fun _ : Fin (a+1) => false))
          (Fin.natAdd q (Fin.natAdd q (f.castAdd 1))) = _
        simp [Fin.append_right]
  change act B.unitary (ket u) y =
    (t:ℂ)*act A.unitary (ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false)))
      (Fin.append (natToBits q k) (Fin.append x (fun _ : Fin a => false)))
  rw [← hue,← hye]
  rw [ket_coordinate,ket_coordinate,show B = F++Rot from rfl,circuit_unitary_append,Matrix.mul_apply]
  have Fentry (z : Qubits (q+(q+(a+1)))) :
      F.unitary z u = if z j = false then A.unitary (z ∘ e) (u ∘ e) else 0 := by
    rw [show F.unitary = embedOp A.unitary e from map_unitary _ _,embedOp,Matrix.of_apply]
    have H : (∀ i ∉ Set.range e, z i = u i) ↔ z j = false := by
      constructor
      · intro hh
        exact (hh j ((E j).mpr rfl)).trans ho.2
      · intro hh i hi
        have e' := (E i).mp hi
        rw [e']
        exact hh.trans ho.2.symm
    by_cases H' : z j = false
    · rw [if_pos H',if_pos (H.mpr H')]
    · rw [if_neg H',if_neg (mt H.mp H')]
  rw [Finset.sum_eq_single y]
  · rw [Rentry,if_pos (fun _ _ => rfl),Fentry,if_pos ho.1]
    simp [scaleRotation]
  · intro z _ hne
    by_cases h : z j = false
    · rw [Rentry,if_neg,zero_mul]
      intro he
      apply hne
      funext i
      by_cases hi : i = j
      · simpa [hi,ho.1] using h
      · exact (he i hi).symm
    · rw [Fentry,if_neg h,mul_zero]
  · simp

open QuantumLTF.Example MeasureTheory Section5Verified.HermiteProposal

private theorem scale_derivatives (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (s : ℝ) :
    deriv (deriv (fun x => s*f x)) = fun x => s*deriv (deriv f) x := by
  have H (x : ℝ) : HasDerivAt f (deriv f x) x := (hf.differentiable (by norm_num) x).hasDerivAt
  have D₁ : deriv (fun x => s*f x) = fun x => s*deriv f x := funext fun x => ((H x).const_mul s).deriv
  have H' : ContDiff ℝ ((1:WithTop ℕ∞)+1) f := by norm_num <;> exact hf
  have h' := ContDiff.deriv' H'
  have H₂ (x : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    (h'.differentiable (by norm_num) x).hasDerivAt
  rw [D₁]
  exact funext fun x => ((H₂ x).const_mul s).deriv

private theorem rescale_square_integral (g : ℝ → ℝ) (s : ℝ) :
    (∫ x, (s*g x)^2) = s^2*(∫ x, (g x)^2) := by
  simp_rw [mul_pow]
  rw [integral_const_mul]

private theorem rescale_sqrt_integral (g : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (∫ x, (s*g x)^2) = s*Real.sqrt (∫ x, (g x)^2) := by
  rw [rescale_square_integral,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]

theorem solution :
    ∃ G C b R H S : ℝ, 0 < G ∧ 0 < C ∧ 0 < b ∧ b < 1 ∧ 0 < R ∧ 0 < H ∧ 0 < S ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ (a : ℕ) (A : Circuit gates12 (q+(q+a))),
          qhtPreservesTag A ∧ ((A.size+2*q+a+1 : ℕ):ℝ) ≤ C*Real.log ((2:ℝ)^q)^3 ∧
          ∀ k : Fin D, ∃ f : ℝ → ℝ,
            ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
            (∫ x, (f x)^2) ≤ R^2 ∧
            Real.sqrt (∫ x, (-deriv (deriv f) x+(x^2/4-1/2)*f x)^2) ≤ H*(D:ℝ) ∧
            Real.sqrt (∫ x, (deriv (deriv f) x)^2) ≤ S*(D:ℝ) ∧
            2*b ≤ (∫ x, section5_hermite_wave k x*f x) ∧
            ‖qhtGoodSamples A k‖ ≤ 1 ∧
            ‖qhtGoodSamples A k - (WithLp.toLp 2 fun z : Qubits q =>
                ((Real.sqrt (gridSpacing (2^q))*f (scalarGrid z) : ℝ) : ℂ))‖ ≤ b*δ/256 := by
  classical
  obtain ⟨K,b₀,R,H,S,B,hb₀,hR,hH,hS,hB,hf⟩ := qht_bulk_profile_properties
  let c := min b₀ 1
  let η := c/1024
  have hc : 0 < c := lt_min hb₀ (by norm_num)
  have hc₁ : c ≤ 1 := min_le_right _ _
  have hc₂ : c ≤ b₀ := min_le_left _ _
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨γ,G,C,hγ,hG,hC,hload⟩ := qht_explicit_profile_loader K B η hB hη
    (fun k => (hf k).2.2.2.2.2.1)
  let t := min 1 γ⁻¹
  let ρ := t*γ
  let b := ρ*c/4
  let C' := C+2/(Real.log 2)^3
  have ht : 0 < t := lt_min (by norm_num) (inv_pos.mpr hγ)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have ht₂ : t ≤ γ⁻¹ := min_le_right _ _
  have hρ : 0 < ρ := mul_pos ht hγ
  have hρ₁ : ρ ≤ 1 := (mul_le_mul_of_nonneg_right ht₂ hγ.le).trans_eq (inv_mul_cancel₀ hγ.ne')
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b < 1 := by
    unfold b
    have H := mul_le_mul hρ₁ hc₁ hc.le (by norm_num : (0:ℝ) ≤ 1)
    linarith
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨G,C',b,ρ*R,ρ*H,ρ*S,hG,by unfold C'; positivity,hb,hb₁,
    mul_pos hρ hR,mul_pos hρ hH,mul_pos hρ hS,?_⟩
  intro D q hD hDq δ hδ hδ₁ hlog hgrid
  obtain ⟨a,A,hA,hAs,hGood⟩ := hload D q hD hDq δ hδ hδ₁ hlog hgrid
  obtain ⟨A',hA's,hA',hScale⟩ := scale_entry q a t ht.le ht₁ A hA
  refine ⟨a+1,A',hA',?_,?_⟩
  · have hq : (1:ℝ) ≤ q := by
      have hh : 1 ≤ q := by
        by_contra! h
        have H' : q = 0 := by omega
        rw [H',pow_zero] at hDq
        omega
      exact_mod_cast hh
    have hlogq : Real.log 2 ≤ Real.log ((2:ℝ)^q) := by
      rw [Real.log_pow]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hlog₂.le
    have h : (A'.size+2*q+(a+1)+1 : ℕ) = (A.size+2*q+a+1)+2 := by omega
    rw [h,Nat.cast_add,Nat.cast_ofNat]
    have hL : (1:ℝ) ≤ Real.log ((2:ℝ)^q)^3/(Real.log 2)^3 := by
      apply (one_le_div (by positivity)).mpr
      exact pow_le_pow_left₀ hlog₂.le hlogq 3
    have hTwo : (2:ℝ) ≤ (2/(Real.log 2)^3)*Real.log ((2:ℝ)^q)^3 := by
      have H' := mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 2)
      calc
        (2:ℝ) = 2*1 := by ring
        _ ≤ 2*(Real.log ((2:ℝ)^q)^3/(Real.log 2)^3) := H'
        _ = _ := by ring
    unfold C'
    rw [add_mul]
    exact add_le_add hAs hTwo
  · intro k
    let f := bulkProfile K k
    let g (x : ℝ) := ρ*f x
    obtain ⟨hcf,hfc,hFn,hE,hD₂,_,hov⟩ := hf k
    obtain ⟨hGoodN,hGoodE⟩ := hGood k
    have hd : (k.val:ℝ)+1 ≤ (D:ℝ) := by exact_mod_cast (show k.val+1 ≤ D by omega)
    have hder := scale_derivatives f hcf ρ
    refine ⟨g,contDiff_const.mul hcf,hfc.mul_left,?_,?_,?_,?_,?_,?_⟩
    · change (∫ x, (ρ*f x)^2) ≤ (ρ*R)^2
      rw [rescale_square_integral,mul_pow ρ R]
      exact mul_le_mul_of_nonneg_left hFn (sq_nonneg ρ)
    · have E : (fun x => -deriv (deriv g) x+(x^2/4-1/2)*g x) =
        fun x => ρ*(-deriv (deriv f) x+(x^2/4-1/2)*f x) := by
        funext x
        rw [show deriv (deriv g) x = ρ*deriv (deriv f) x from congrFun hder x]
        unfold g
        ring
      rw [show (fun x => (-deriv (deriv g) x+(x^2/4-1/2)*g x)^2) =
        (fun x => (ρ*(-deriv (deriv f) x+(x^2/4-1/2)*f x))^2) from congrArg (fun u : ℝ → ℝ => fun x => (u x)^2) E,
        rescale_sqrt_integral _ hρ.le]
      have h := mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hd hH.le)) hρ.le
      simpa only [mul_assoc] using h
    · rw [show deriv (deriv g) = fun x => ρ*deriv (deriv f) x from hder,rescale_sqrt_integral _ hρ.le]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hD₂.trans (mul_le_mul_of_nonneg_left hd hS.le)) hρ.le
    · have E : (∫ x, section5_hermite_wave k x*g x) = ρ*(∫ x, section5_hermite_wave k x*f x) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with x
        unfold g
        ring
      rw [E]
      have h := mul_le_mul_of_nonneg_left (hc₂.trans hov) hρ.le
      unfold b
      nlinarith
    · rw [hScale,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left hGoodN ht.le).trans (by simpa using ht₁)
    · let W : EuclideanSpace ℂ (Qubits q) := WithLp.toLp 2 fun z =>
        ((Real.sqrt (gridSpacing (2^q))*(γ*f (scalarGrid z)) : ℝ) : ℂ)
      have E : (WithLp.toLp 2 fun z : Qubits q => ((Real.sqrt (gridSpacing (2^q))*g (scalarGrid z) : ℝ):ℂ)) =
        (t:ℂ) • W := by
        ext z
        change ((Real.sqrt (gridSpacing (2^q))*(ρ*f (scalarGrid z)):ℝ):ℂ) =
          (t:ℂ)*((Real.sqrt (gridSpacing (2^q))*(γ*f (scalarGrid z)):ℝ):ℂ)
        unfold ρ
        push_cast
        ring
      rw [hScale,E,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left hGoodE ht.le).trans_eq (by unfold b ρ η; ring)
