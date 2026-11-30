-- Prove2me | solution 1 for ChvatalOneHard398.SAT.proposition_24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:27:54.464129+00:00
-- url     : https://prove2.me/submissions/01c9d847-de14-48de-8a2f-853c8a824c4e

import Mathlib
import Definitions.hex_e8.hex_23.Def_ChvatalOneHard398_SAT_Geometry
import Definitions.hex_0b.hex_51.Def_ChvatalOneHard398_SAT_Functional
import Definitions.hex_d3.hex_71.Def_ChvatalOneHard398_SAT_Residue
import Theorems.hex_be.hex_2e.Thm_ChvatalOneHard398_SAT_lemma_19
import Theorems.hex_8b.hex_7a.Thm_ChvatalOneHard398_SAT_lemma_21_core
import Theorems.hex_09.hex_db.Thm_ChvatalOneHard398_SAT_lemma_22
import Theorems.hex_02.hex_96.Thm_ChvatalOneHard398_SAT_lemma_23
import Theorems.hex_55.hex_6e.Thm_ChvatalOneHard398_SAT_residueSystem_structure
open Matrix CombOpt.ChvatalRank ChvatalOneHard398.SAT
open scoped BigOperators
namespace P24A
theorem cg_integral {n : ℕ} (R : Set (Fin n → ℝ)) (c : Fin n → ℤ) (θ : ℝ) (hθ : θ < 1)
    (hw : ∀ y ∈ R, ∀ y' ∈ R, (fun k => (c k : ℝ)) ⬝ᵥ y - (fun k => (c k:ℝ)) ⬝ᵥ y' ≤ θ)
    {x : Fin n → ℝ} (hx : x ∈ chvatalClosure R) : ∃ k : ℤ, (fun k => (c k : ℝ)) ⬝ᵥ x = k := by
  set cr : Fin n → ℝ := fun k => (c k : ℝ) with hcr
  obtain ⟨hxR, hcut⟩ := hx
  set S := (fun y => cr ⬝ᵥ y) '' R
  have hne : S.Nonempty := ⟨_, x, hxR, rfl⟩
  have hbdd : BddAbove S := ⟨cr ⬝ᵥ x + θ, by rintro _ ⟨y, hy, rfl⟩; linarith [hw y hy x hxR]⟩
  have hbddb : BddBelow S := ⟨cr ⬝ᵥ x - θ, by rintro _ ⟨y, hy, rfl⟩; linarith [hw x hxR y hy]⟩
  set d := sSup S
  set e := sInf S
  have hd : ∀ y ∈ R, cr ⬝ᵥ y ≤ d := fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
  have he : ∀ y ∈ R, e ≤ cr ⬝ᵥ y := fun y hy => csInf_le hbddb ⟨y, hy, rfl⟩
  have hde : d - θ ≤ e := by
    apply le_csInf hne
    rintro _ ⟨y', hy', rfl⟩
    have : d ≤ θ + cr ⬝ᵥ y' :=
      csSup_le hne (by rintro _ ⟨y, hy, rfl⟩; linarith [hw y hy y' hy'])
    linarith
  have hintc : IsIntegralVector cr := fun k => ⟨c k, rfl⟩
  have hintn : IsIntegralVector (-cr) := fun k => ⟨-c k, by simp [cr]⟩
  have h1 : cr ⬝ᵥ x ≤ ((⌊d⌋ : ℤ) : ℝ) := hcut cr _ ⟨hintc, d, hd, rfl⟩
  have h2 : (-cr) ⬝ᵥ x ≤ ((⌊-e⌋ : ℤ) : ℝ) :=
    hcut (-cr) _ ⟨hintn, -e, fun y hy => by rw [neg_dotProduct]; linarith [he y hy], rfl⟩
  rw [neg_dotProduct] at h2
  have h4 : ⌊d + -e⌋ < 1 := Int.floor_lt.mpr (by push_cast; linarith)
  have h3 : ⌊d⌋ + ⌊-e⌋ ≤ ⌊d + -e⌋ := Int.le_floor_add _ _
  refine ⟨⌊d⌋, le_antisymm h1 ?_⟩
  have h5 : ((⌊d⌋ : ℤ):ℝ) ≤ -((⌊-e⌋:ℤ):ℝ) := by
    have : ⌊d⌋ ≤ -⌊-e⌋ := by omega
    exact_mod_cast this
  linarith
theorem dot_integral {n : ℕ} {c x : Fin n → ℝ} (hc : IsIntegralVector c) (hx : IsIntegralVector x) :
    ∃ k : ℤ, c ⬝ᵥ x = k := by
  choose kc hkc using hc
  choose kx hkx using hx
  refine ⟨∑ i, kc i * kx i, ?_⟩
  simp [dotProduct, hkc, hkx]
theorem polyhedron_convex {n : ℕ} (R : Set (Fin n → ℝ)) (hR : IsRationalPolyhedron R) :
    Convex ℝ R := by
  obtain ⟨m, A, b, rfl⟩ := hR
  intro x hx y hy s t hs ht hst
  simp only [RobustToDynamics.polyhedron, Set.mem_setOf_eq] at hx hy ⊢
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  intro i
  have h1 := hx i
  have h2 := hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : s * (A.map (Rat.cast : ℚ → ℝ) *ᵥ x) i + t * (A.map (Rat.cast : ℚ → ℝ) *ᵥ y) i ≤
      s * (b i : ℝ) + t * (b i : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hs
    have := mul_le_mul_of_nonneg_left h2 ht
    linarith
  calc _ ≤ s * (b i : ℝ) + t * (b i : ℝ) := this
    _ = (b i : ℝ) := by rw [← add_mul, hst, one_mul]
theorem hull_sub_closure {n : ℕ} (R : Set (Fin n → ℝ)) (hR : IsRationalPolyhedron R) :
    integerHull R ⊆ chvatalClosure R := by
  apply convexHull_min
  · rintro x ⟨hxR, hxi⟩
    refine ⟨hxR, fun c t ⟨hc, d, hv, ht⟩ => ?_⟩
    obtain ⟨k, hk⟩ := dot_integral hc hxi
    rw [ht, hk]
    have : (k : ℝ) ≤ d := hk ▸ hv x hxR
    exact_mod_cast Int.le_floor.mpr this
  · intro x hx y hy s t hs ht hst
    refine ⟨polyhedron_convex R hR hx.1 hy.1 hs ht hst, fun c u hcu => ?_⟩
    have h1 := hx.2 c u hcu
    have h2 := hy.2 c u hcu
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left h1 hs
    have := mul_le_mul_of_nonneg_left h2 ht
    have : s * u + t * u = u := by rw [← add_mul, hst, one_mul]
    linarith
def IsIntLinOn {n : ℕ} (P : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ c : Fin n → ℤ, ∀ y ∈ P, f y = (fun k => (c k : ℝ)) ⬝ᵥ y
variable {n : ℕ} {P : Set (Fin n → ℝ)}
theorem IsIntLinOn.add {f g : (Fin n → ℝ) → ℝ} (hf : IsIntLinOn P f) (hg : IsIntLinOn P g) :
    IsIntLinOn P (fun y => f y + g y) := by
  obtain ⟨c, hc⟩ := hf; obtain ⟨d, hd⟩ := hg
  refine ⟨c + d, fun y hy => ?_⟩
  show f y + g y = _
  rw [hc y hy, hd y hy, ← add_dotProduct]; congr 1; ext k; simp
theorem IsIntLinOn.zsmul {f : (Fin n → ℝ) → ℝ} (hf : IsIntLinOn P f) (z : ℤ) :
    IsIntLinOn P (fun y => (z : ℝ) * f y) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨z • c, fun y hy => ?_⟩
  show (z:ℝ) * f y = _
  rw [hc y hy, ← smul_eq_mul, ← smul_dotProduct]; congr 1; ext k; simp
theorem IsIntLinOn.neg {f : (Fin n → ℝ) → ℝ} (hf : IsIntLinOn P f) :
    IsIntLinOn P (fun y => - f y) := by
  have := hf.zsmul (-1); simpa using this
theorem IsIntLinOn.sub {f g : (Fin n → ℝ) → ℝ} (hf : IsIntLinOn P f) (hg : IsIntLinOn P g) :
    IsIntLinOn P (fun y => f y - g y) := by
  have := hf.add hg.neg; simpa [sub_eq_add_neg] using this
theorem IsIntLinOn.zero : IsIntLinOn P (fun _ => 0) := ⟨0, fun y _ => by simp⟩
theorem IsIntLinOn.congr {f g : (Fin n → ℝ) → ℝ} (hf : IsIntLinOn P f) (h : ∀ y ∈ P, g y = f y) :
    IsIntLinOn P g := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun y hy => by rw [h y hy, hc y hy]⟩
theorem IsIntLinOn.coord (u : ℕ) : IsIntLinOn P (fun y => coord y u) := by
  by_cases hu : u < n
  · refine ⟨fun k => if k = ⟨u, hu⟩ then 1 else 0, fun y _ => ?_⟩
    simp [ChvatalOneHard398.SAT.coord, hu, dotProduct]
  · refine ⟨0, fun y _ => ?_⟩
    simp [ChvatalOneHard398.SAT.coord, hu]
theorem IsIntLinOn.list_sum {α : Type} (L : List α) (f : α → (Fin n → ℝ) → ℝ)
    (hf : ∀ a ∈ L, IsIntLinOn P (f a)) : IsIntLinOn P (fun y => (L.map fun a => f a y).sum) := by
  induction L with
  | nil => simpa using (IsIntLinOn.zero (P := P))
  | cons a L ih =>
    have h1 := hf a (by simp)
    have h2 := ih (fun b hb => hf b (by simp [hb]))
    simpa using h1.add h2
theorem IsIntLinOn.finset_sum {α : Type} (s : Finset α) (f : α → (Fin n → ℝ) → ℝ)
    (hf : ∀ a ∈ s, IsIntLinOn P (f a)) : IsIntLinOn P (fun y => ∑ a ∈ s, f a y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsIntLinOn.zero (P := P))
  | insert a s ha ih =>
    have h1 := hf a (by simp)
    have h2 := ih (fun b hb => hf b (by simp [hb]))
    have := h1.add h2
    refine this.congr (fun y _ => ?_)
    rw [Finset.sum_insert ha]
theorem IsIntLinOn.evalLinear (c : IntLinear) : IsIntLinOn P (fun y => evalLinear c y) := by
  unfold ChvatalOneHard398.SAT.evalLinear
  exact IsIntLinOn.list_sum c (fun uz y => (uz.2 : ℝ) * ChvatalOneHard398.SAT.coord y uz.1)
    (fun uz _ => (IsIntLinOn.coord uz.1).zsmul uz.2)
theorem lsum_range (k : ℕ) (f : ℕ → ℝ) : ((List.range k).map f).sum = ∑ a ∈ Finset.range k, f a := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
end P24A
open ChvatalOneHard398.SAT
open scoped BigOperators
namespace P24B
theorem foldl_max_ge (l : List ℕ) : ∀ init : ℕ, init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max init a)
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩
theorem le_pmax (a : Params) {j : ℕ} (hj : j < a.p.length) : a.p[j]! ≤ a.pmax := by
  rw [getElem!_pos a.p j hj]
  exact (foldl_max_ge a.p 0).2 _ (List.getElem_mem hj)
theorem decomp_list (p : List ℕ) : ∀ r < p.sum, ∃ j < p.length, ∃ l < p[j]!, r = (p.take j).sum + l := by
  induction p with
  | nil => intro r hr; simp at hr
  | cons q ps ih =>
    intro r hr
    simp only [List.sum_cons] at hr
    by_cases hrq : r < q
    · exact ⟨0, by simp, r, by simpa using hrq, by simp⟩
    · obtain ⟨j, hj, l, hl, hr'⟩ := ih (r - q) (by omega)
      refine ⟨j+1, by simpa using hj, l, ?_, ?_⟩
      · have : (q :: ps)[j+1]! = ps[j]! := by
          rw [getElem!_pos _ _ (by simp; omega), getElem!_pos ps j hj]; simp
        rw [this]; exact hl
      · simp only [List.take_succ_cons, List.sum_cons]; omega
theorem decomp_free (a : Params) {u : ℕ} (hu : u < a.m * a.p.sum) :
    ∃ i < a.m, ∃ j < a.p.length, ∃ l < a.p[j]!, u = a.freeID i j l := by
  have hpos : 0 < a.p.sum := by
    rcases Nat.eq_zero_or_pos a.p.sum with h | h
    · rw [h] at hu; simp at hu
    · exact h
  obtain ⟨j, hj, l, hl, hr⟩ := decomp_list a.p (u % a.p.sum) (Nat.mod_lt _ hpos)
  refine ⟨u / a.p.sum, ?_, j, hj, l, hl, ?_⟩
  · exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu)
  · unfold Params.freeID
    rw [Nat.add_assoc, ← hr]
    exact (Nat.div_add_mod' u a.p.sum).symm
theorem take_sum_add_lt (p : List ℕ) {j : ℕ} (hj : j < p.length) {v : ℕ} (hv : v < p[j]!) :
    (p.take j).sum + v < p.sum := by
  have h1 := List.sum_take_add_sum_drop p j
  have h2 : (p.drop j).sum = p[j] + (p.drop (j+1)).sum := by
    rw [List.drop_eq_getElem_cons hj, List.sum_cons]
  rw [getElem!_pos p j hj] at hv
  omega
theorem freeID_lt (a : Params) {i j v : ℕ} (hi : i < a.m) (hj : j < a.p.length) (hv : v < a.p[j]!) :
    a.freeID i j v < a.m * a.p.sum := by
  unfold Params.freeID
  have := take_sum_add_lt a.p hj hv
  have : i * a.p.sum + a.p.sum ≤ a.m * a.p.sum := by
    have := Nat.mul_le_mul_right a.p.sum (Nat.succ_le_of_lt hi); simpa [Nat.succ_mul] using this
  omega
theorem prod_pos (a : Params) (ha : a.Valid) : 0 < a.prod := by
  obtain ⟨_, _, h1, _, _, _, h2, _⟩ := ha
  have : 2 ≤ 2 ^ a.h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a.h := Nat.pow_le_pow_right (by norm_num) h1
  unfold Params.prod at *; omega
theorem dvd_prod (a : Params) {j : ℕ} (hj : j < a.p.length) : a.p[j]! ∣ a.prod := by
  rw [getElem!_pos a.p j hj]; exact List.dvd_prod (List.getElem_mem hj)
theorem coprime_ne (a : Params) (ha : a.Valid) {j j' : ℕ} (hj : j < a.p.length) (hj' : j' < a.p.length)
    (hne : j ≠ j') : Nat.Coprime a.p[j]! a.p[j']! := by
  obtain ⟨_, _, _, _, _, hpw, _, _⟩ := ha
  rw [getElem!_pos a.p j hj, getElem!_pos a.p j' hj']
  rw [List.pairwise_iff_getElem] at hpw
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hpw j j' hj hj' h
  · exact (hpw j' j hj' hj h).symm
theorem coprime_quot (a : Params) (ha : a.Valid) {j : ℕ} (hj : j < a.p.length) :
    Nat.Coprime (a.prod / a.p[j]!) a.p[j]! := by
  have hq : 0 < a.p[j]! := by
    have hmem : a.p[j]! ∈ a.p := by rw [getElem!_pos a.p j hj]; exact List.getElem_mem hj
    have := ha.2.2.2.2.1 _ hmem; omega
  have heq : a.prod / a.p[j]! = (a.p.eraseIdx j).prod := by
    have := List.CommMonoid.mul_prod_eraseIdx hj
    rw [← getElem!_pos a.p j hj] at this
    unfold Params.prod
    rw [← this, Nat.mul_div_cancel_left _ hq]
  rw [heq, Nat.coprime_comm, Nat.coprime_list_prod_right_iff]
  intro n hn
  obtain ⟨i, hi, hij, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hn
  have := coprime_ne a ha hj hi (Ne.symm hij)
  rwa [getElem!_pos a.p i hi] at this
theorem iota_cong (a : Params) (ha : a.Valid) {j j' : ℕ} (hj : j < a.p.length) (hj' : j' < a.p.length) :
    ∃ n : ℤ, ((a.iota j' : ℕ) : ℤ) - (if j' = j then 1 else 0) = (a.p[j]! : ℤ) * n := by
  have hPi := prod_pos a ha
  set q := a.p[j]! with hq
  set q' := a.p[j']! with hq'
  set b := a.prod / q'
  set x : ℤ := (b : ℤ) * Nat.gcdA b q'
  have hiota : ((a.iota j' : ℕ) : ℤ) = x % (a.prod : ℤ) := by
    unfold Params.iota
    simp only
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hPi.ne'))]
  have hqPi : (q : ℤ) ∣ (a.prod : ℤ) := by exact_mod_cast dvd_prod a hj
  have hmod : (q : ℤ) ∣ x % (a.prod : ℤ) - x := by
    rw [Int.emod_def]
    have : x - (a.prod : ℤ) * (x / a.prod) - x = -((a.prod : ℤ) * (x / a.prod)) := by ring
    rw [this]
    exact (Dvd.dvd.mul_right hqPi _).neg_right
  rw [hiota]
  by_cases hjj : j' = j
  · subst hjj
    simp only [if_true]
    have hg : ((Nat.gcd b q : ℕ) : ℤ) = b * Nat.gcdA b q + q * Nat.gcdB b q := Nat.gcd_eq_gcd_ab b q
    have hcop : Nat.gcd b q = 1 := coprime_quot a ha hj
    rw [hcop] at hg
    obtain ⟨k, hk⟩ := hmod
    refine ⟨k - Nat.gcdB b q, ?_⟩
    have : x % (a.prod : ℤ) = x + q * k := by linarith
    rw [this]
    simp only [x] at hg ⊢
    push_cast at hg
    linarith
  · simp only [hjj, if_false, sub_zero]
    have hqb : (q : ℤ) ∣ (b : ℤ) := by
      have hdvd : q' ∣ a.prod := dvd_prod a hj'
      have hcop : Nat.Coprime q q' := coprime_ne a ha hj hj' (Ne.symm hjj)
      have h1 : q ∣ q' * b := by rw [Nat.mul_div_cancel' hdvd]; exact dvd_prod a hj
      exact_mod_cast hcop.dvd_of_dvd_mul_left h1
    have hqx : (q : ℤ) ∣ x := Dvd.dvd.mul_right hqb _
    have := dvd_add hmod hqx
    simp only [sub_add_cancel] at this
    exact this
end P24B
open ChvatalOneHard398.SAT
open scoped BigOperators
namespace P24C
theorem forIn_id_append {α β : Type} (L : List α) (init : List β) (f : α → List β) :
    (forIn (m := Id) L init (fun a s => pure (ForInStep.yield (s ++ f a)))) = init ++ L.flatMap f := by
  induction L generalizing init with
  | nil => simp; rfl
  | cons a L ih => simp; rfl
theorem forIn_id_append' {α β : Type} (L : List α) (init : List β) (f : α → List β)
    (body : α → List β → Id (ForInStep (List β)))
    (h : ∀ a s, body a s = pure (ForInStep.yield (s ++ f a))) :
    forIn (m := Id) L init body = init ++ L.flatMap f := by
  rw [show body = fun a s => pure (ForInStep.yield (s ++ f a)) from funext fun a => funext fun s => h a s]
  exact forIn_id_append L init f
def auxRow (X : Functional) (j : ℕ) : Clause :=
  ((List.range (2 ^ X.gates[j]!.inputs.length)).map
    (fun v => (⟨X.base j + X.gates[j]!.outputs + v,true⟩ : Literal))).toFinset
def inRow (X : Functional) (j l : ℕ) : Clause :=
  ((⟨X.gates[j]!.inputs[l]!,false⟩ : Literal) ::
    (((List.range (2 ^ X.gates[j]!.inputs.length)).filter fun v => Nat.testBit v l).map
      fun v => (⟨X.base j + X.gates[j]!.outputs + v,true⟩ : Literal))).toFinset
def outRow (X : Functional) (j o : ℕ) : Clause :=
  ((⟨X.base j + o,false⟩ : Literal) ::
    (((List.range (2 ^ X.gates[j]!.inputs.length)).filter
      fun v => (X.gates[j]!.table[v]!).getD o false).map
      fun v => (⟨X.base j + X.gates[j]!.outputs + v,true⟩ : Literal))).toFinset
def gateRows (X : Functional) (j : ℕ) : List Clause :=
  [auxRow X j] ++ (List.range X.gates[j]!.inputs.length).map (inRow X j) ++
    (List.range X.gates[j]!.outputs).map (outRow X j)
theorem functionalExact_clauses (X : Functional) : (functionalExact X).clauses =
    X.choices.map (fun I => I.image (fun u => (⟨u,true⟩ : Literal))) ++
      (List.range X.gates.length).flatMap (gateRows X) ++
      X.fixings.map (fun ub => ({⟨ub.1,ub.2⟩} : Clause)) := by
  simp only [functionalExact, Id.run, bind_pure_comp, forIn_id_append]
  rw [forIn_id_append' _ _ (gateRows X)]
  · rfl
  · intro j s
    simp only [gateRows, auxRow, inRow, outRow, List.append_assoc, List.flatMap_singleton', List.map_eq_flatMap]
    change Id.run _ = Id.run _
    simp only [Id.run_bind, Id.run_map, Id.run_pure, List.append_assoc]
    simp only [Id.run, List.append_assoc]
theorem coord_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (u : ℕ) :
    0 ≤ coord x u ∧ coord x u ≤ 1 := by
  unfold coord; split_ifs <;> simp [hx]
theorem literalValue_pos {n : ℕ} (x : Fin n → ℝ) (u : ℕ) :
    literalValue x ⟨u,true⟩ = coord x u := by
  simp [literalValue, coord]
theorem choice_sum (a : Params)
    (hch : (residueSystem a).model.choices = (List.range a.m).flatMap (fun i =>
      (List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)))
    {y : Fin (residueSystem a).model.dim → ℝ} (hy : y ∈ residuePoly a) {i j : ℕ}
    (hi : i < a.m) (hj : j < a.p.length) :
    ∑ v ∈ Finset.range a.p[j]!, coord y (a.freeID i j v) = 1 := by
  set I := ((List.range a.p[j]!).map (a.freeID i j)).toFinset
  have hI : I ∈ (residueSystem a).model.choices := by
    rw [hch, List.mem_flatMap]
    exact ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
  have hT : I.image (fun u => (⟨u,true⟩ : Literal)) ∈ (functionalExact (residueSystem a).model).clauses := by
    rw [functionalExact_clauses]
    simp only [List.mem_append]
    left; left
    exact List.mem_map.mpr ⟨I, hI, rfl⟩
  have h1 := hy.2 _ hT
  rw [Finset.sum_image (fun u _ v _ h => by simpa using h)] at h1
  replace h1 : ∑ x ∈ I, coord y x = 1 := by
    rw [← h1]; exact Finset.sum_congr rfl (fun u _ => (literalValue_pos y u).symm)
  have hI' : I = (Finset.range a.p[j]!).image (a.freeID i j) := by
    ext u; simp [I]
  rw [hI', Finset.sum_image (fun u _ v _ h => by unfold Params.freeID at h; omega)] at h1
  exact h1
theorem poly_box {a : Params} {y : Fin (residueSystem a).model.dim → ℝ} (hy : y ∈ residuePoly a) (u : ℕ) :
    0 ≤ coord y u ∧ coord y u ≤ 1 := coord_nonneg hy.1 u
end P24C
open scoped BigOperators
namespace P24D
noncomputable def gf (l a : ℕ) : ℝ := if a < l then 0 else -1
theorem pair_bound (q l a b : ℕ) (hq : 1 ≤ q) (ha : a < q) (hb : b < q) :
    (gf l a + (a:ℝ)/q) - (gf l b + (b:ℝ)/q) ≤ 1 - 1/(q:ℝ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have key : ((a:ℝ) - b) + q * (gf l a - gf l b) ≤ q - 1 := by
    have ha' : (a:ℝ) + 1 ≤ q := by exact_mod_cast ha
    have hb' : (b:ℝ) + 1 ≤ q := by exact_mod_cast hb
    have ha0 : (0:ℝ) ≤ a := by positivity
    have hb0 : (0:ℝ) ≤ b := by positivity
    unfold gf
    by_cases h1 : a < l <;> by_cases h2 : b < l <;> simp only [h1, h2, if_true, if_false]
    · linarith
    · have : (a:ℝ) + 1 ≤ b := by exact_mod_cast (by omega : a + 1 ≤ b)
      linarith
    · linarith
    · linarith
  have : (gf l a + (a:ℝ)/q) - (gf l b + (b:ℝ)/q) = (((a:ℝ) - b) + q * (gf l a - gf l b)) / q := by
    field_simp; ring
  rw [this, div_le_iff₀ hq']
  have : (1 - 1/(q:ℝ)) * q = q - 1 := by field_simp
  linarith
theorem simplex_width (q l : ℕ) (hq : 1 ≤ q) (s s' : ℕ → ℝ) (hs : ∀ a, 0 ≤ s a) (hs' : ∀ a, 0 ≤ s' a)
    (h1 : ∑ a ∈ Finset.range q, s a = 1) (h1' : ∑ a ∈ Finset.range q, s' a = 1) :
    ∑ a ∈ Finset.range q, (gf l a + (a:ℝ)/q) * s a - ∑ b ∈ Finset.range q, (gf l b + (b:ℝ)/q) * s' b
      ≤ 1 - 1/(q:ℝ) := by
  set f : ℕ → ℝ := fun a => gf l a + (a:ℝ)/q
  have e1 : ∑ a ∈ Finset.range q, f a * s a = ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, f a * s a * s' b := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.mul_sum, h1', mul_one]
  have e2 : ∑ b ∈ Finset.range q, f b * s' b = ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, f b * s a * s' b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
  have e3 : (1 - 1/(q:ℝ)) = ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, (1 - 1/(q:ℝ)) * s a * s' b := by
    simp only [← Finset.mul_sum, h1', mul_one]
    rw [h1, mul_one]
  show ∑ a ∈ Finset.range q, f a * s a - ∑ b ∈ Finset.range q, f b * s' b ≤ _
  rw [e1, e2, e3, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro a ha
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro b hb
  have hp := pair_bound q l a b hq (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have hab : 0 ≤ s a * s' b := mul_nonneg (hs a) (hs' b)
  have : f a * s a * s' b - f b * s a * s' b = (f a - f b) * (s a * s' b) := by ring
  rw [this, mul_assoc]
  exact mul_le_mul_of_nonneg_right hp hab
theorem box_width {m : ℕ} (w C C' : Fin m → ℝ) (M : ℝ) (hC : ∀ k, 0 ≤ C k ∧ C k ≤ M)
    (hC' : ∀ k, 0 ≤ C' k ∧ C' k ≤ M) :
    ∑ k, w k * C k - ∑ k, w k * C' k ≤ M * ∑ k, |w k| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have h1 : |C k - C' k| ≤ M := by
    rw [abs_le]; constructor <;> linarith [hC k, hC' k]
  calc w k * C k - w k * C' k = w k * (C k - C' k) := by ring
    _ ≤ |w k * (C k - C' k)| := le_abs_self _
    _ = |w k| * |C k - C' k| := abs_mul _ _
    _ ≤ |w k| * M := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = M * |w k| := mul_comm _ _
theorem gf_diff (l a : ℕ) : gf (l+1) a - gf l a = if a = l then 1 else 0 := by
  unfold gf
  by_cases h1 : a < l
  · have : a < l + 1 := by omega
    have : a ≠ l := by omega
    simp [*]
  · by_cases h2 : a = l
    · subst h2; simp
    · have : ¬ a < l + 1 := by omega
      simp [*]
end P24D
open scoped BigOperators
open ChvatalOneHard398.SAT
namespace P24Lat
noncomputable def Zb (m : ℕ) : Module.Basis (Fin m) ℝ (E m) := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
lemma zVec_mem_Z {m : ℕ} (t : Fin m → ℤ) : zVec t ∈ Submodule.span ℤ (Set.range (Zb m)) := by
  rw [Module.Basis.mem_span_iff_repr_mem]
  intro i
  refine ⟨t i, ?_⟩
  simp [Zb, zVec]
lemma cong_le {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) :
    congruenceLattice D H ≤ Submodule.span ℤ (Set.range (Zb m)) := by
  rw [congruenceLattice, Submodule.span_le]
  rintro _ ⟨t, _, rfl⟩
  exact zVec_mem_Z t
instance cong_discrete {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) :
    DiscreteTopology (congruenceLattice D H) := by
  have h : DiscreteTopology ((Submodule.span ℤ (Set.range (Zb m)) : Submodule ℤ (E m)) : Set (E m)) :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (Zb m))))
  exact DiscreteTopology.of_subset h (cong_le D H)
lemma kernel_ek {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) (k : Fin m) :
    (fun j => if j = k then (D:ℤ) else 0) ∈ congruenceKernel D H := by
  intro i
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Dvd.intro_left _ rfl
lemma cong_isZLattice {m r : ℕ} (D : ℕ) (hD : 1 ≤ D) (H : Matrix (Fin r) (Fin m) ℤ) :
    IsZLattice ℝ (congruenceLattice D H) := by
  refine ⟨?_⟩
  rw [eq_top_iff, ← (Zb m).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have hmem : zVec (fun j => if j = k then (D:ℤ) else 0) ∈
      Submodule.span ℝ (congruenceLattice D H : Set (E m)) :=
    Submodule.subset_span (Submodule.subset_span ⟨_, kernel_ek D H k, rfl⟩)
  have heq : Zb m k = ((D:ℝ)⁻¹) • zVec (fun j => if j = k then (D:ℤ) else 0) := by
    have hD' : (D:ℝ) ≠ 0 := by positivity
    ext j
    simp only [Zb, zVec, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_toBasis]
    by_cases hj : j = k
    · subst hj; simp [hD']
    · simp [hj]
  rw [SetLike.mem_coe, heq]
  exact Submodule.smul_mem _ _ hmem
theorem exists_basis {m r : ℕ} (D : ℕ) (hD : 1 ≤ D) (H : Matrix (Fin r) (Fin m) ℤ) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ, B.det ≠ 0 ∧ lattice B = congruenceLattice D H := by
  haveI := cong_isZLattice D hD H
  let b := Module.Free.chooseBasis ℤ (congruenceLattice D H)
  let b' := b.ofZLatticeBasis ℝ (congruenceLattice D H)
  have hspan : Submodule.span ℤ (Set.range b') = congruenceLattice D H :=
    b.ofZLatticeBasis_span ℝ (congruenceLattice D H)
  let e := b'.indexEquiv (Zb m)
  let bv := b'.reindex e
  refine ⟨(Zb m).toMatrix bv, ?_, ?_⟩
  · rw [← Module.Basis.det_apply]
    exact ((Zb m).isUnit_det bv).ne_zero
  · rw [← hspan, lattice]
    have hr : Set.range (fun j : Fin m => (WithLp.toLp 2 (fun i : Fin m => (Zb m).toMatrix bv i j) : E m))
        = Set.range b' := by
      have : (fun j : Fin m => (WithLp.toLp 2 (fun i : Fin m => (Zb m).toMatrix bv i j) : E m))
          = b' ∘ e.symm := by
        funext j
        ext i
        simp [Module.Basis.toMatrix_apply, bv, Zb]
      rw [this, Set.range_comp, e.symm.range_eq_univ, Set.image_univ]
    rw [hr]
end P24Lat
open scoped BigOperators
open Matrix CombOpt.ChvatalRank ChvatalOneHard398.SAT P24A
namespace P24E
theorem V_eq (a : Params) (ha : a.Valid) (i : Fin a.m) {j : ℕ} (hj : j < a.p.length)
    (nf : ℕ → ℤ)
    (hnf : ∀ j', j' < a.p.length → ((a.iota j' : ℕ) : ℤ) - (if j' = j then 1 else 0) = (a.p[j]! : ℤ) * nf j')
    (y : Fin (residueSystem a).model.dim → ℝ) :
    residueV a y i = ∑ v ∈ Finset.range a.p[j]!, (v:ℝ) * coord y (a.freeID i.val j v) +
      (a.p[j]! : ℝ) * ∑ j' ∈ Finset.range a.p.length, ∑ v ∈ Finset.range a.p[j']!,
        ((nf j' * v : ℤ) : ℝ) * coord y (a.freeID i.val j' v) := by
  unfold residueV
  simp only [P24A.lsum_range]
  have h1 : ∀ j' ∈ Finset.range a.p.length, ∑ v ∈ Finset.range a.p[j']!,
      ((a.iota j' * v : ℕ) : ℝ) * coord y (a.freeID i.val j' v) =
      (if j' = j then ∑ v ∈ Finset.range a.p[j']!, (v:ℝ) * coord y (a.freeID i.val j' v) else 0) +
      (a.p[j]! : ℝ) * ∑ v ∈ Finset.range a.p[j']!, ((nf j' * v : ℤ) : ℝ) * coord y (a.freeID i.val j' v) := by
    intro j' hj'
    have hc : ((a.iota j' : ℕ) : ℝ) = (if j' = j then 1 else 0) + (a.p[j]! : ℝ) * (nf j' : ℝ) := by
      have := hnf j' (Finset.mem_range.mp hj')
      have h2 : ((a.iota j' : ℕ) : ℤ) = (if j' = j then 1 else 0) + (a.p[j]! : ℤ) * nf j' := by linarith
      have h3 : (((a.iota j' : ℕ) : ℤ) : ℝ) = (((if j' = j then 1 else 0) + (a.p[j]! : ℤ) * nf j' : ℤ) : ℝ) := by
        rw [h2]
      rw [show ((a.iota j' : ℕ) : ℝ) = (((a.iota j' : ℕ) : ℤ) : ℝ) by push_cast; rfl, h3]
      push_cast; split_ifs <;> simp
    rw [Finset.mul_sum]
    split_ifs with hjj
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      push_cast; rw [hc, if_pos hjj]; ring
    · rw [zero_add]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      push_cast; rw [hc, if_neg hjj]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr hj), Finset.mul_sum]
theorem wc_eq {m r : ℕ} (w C u : Fin m → ℝ) (z d ζ : Fin r → ℝ) (H : Fin r → Fin m → ℝ) (D : ℝ)
    (hw : ∀ k, w k = (∑ s, H s k * z s) / D + u k)
    (hz : ∀ s, ((∑ k, H s k * C k) - d s) / D = ζ s) :
    ∑ k, w k * C k - ∑ s, z s * d s / D = ∑ s, z s * ζ s + ∑ k, u k * C k := by
  have hL : ∑ k, w k * C k = ∑ s, ∑ k, z s * H s k * C k / D + ∑ k, u k * C k := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hw k, add_mul, Finset.sum_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    ring
  have hR : ∑ s, z s * ζ s = ∑ s, ∑ k, z s * H s k * C k / D - ∑ s, z s * d s / D := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← hz s, mul_div_assoc', mul_sub, Finset.mul_sum, sub_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  linarith
theorem residueC_intLin (a : Params) (k : Fin a.m) :
    IsIntLinOn (residuePoly a) (fun y => residueC a y k) := by
  unfold residueC
  refine (IsIntLinOn.list_sum (List.range a.h)
    (fun l y => (((2:ℤ)^l : ℤ) : ℝ) * coord y (((residueSystem a).rho[k.val]!).getD l 0))
    (fun l _ => (IsIntLinOn.coord _).zsmul _)).congr (fun y _ => ?_)
  push_cast; rfl
theorem key (a : Params) (ha : a.Valid) (hthin : IsThin a) (i : Fin a.m) {j : ℕ} (hj : j < a.p.length) :
    ∃ (F : ℕ → (Fin (residueSystem a).model.dim → ℝ) → ℝ) (θ : ℝ), θ < 1 ∧
      (∀ l, IsIntLinOn (residuePoly a) (F l)) ∧
      (∀ l, ∀ y ∈ residuePoly a, ∀ y' ∈ residuePoly a, F l y - F l y' ≤ θ) ∧
      (∀ l < a.p[j]!, ∀ y, F (l+1) y - F l y = coord y (a.freeID i.val j l)) := by
  have ha0 := ha
  obtain ⟨hm, hr, hh, hD, hp2, hpw, hprod, hH⟩ := ha0
  set qn := a.p[j]! with hqn
  have hmem : qn ∈ a.p := by rw [hqn, getElem!_pos a.p j hj]; exact List.getElem_mem hj
  have hq2 : 2 ≤ qn := hp2 _ hmem
  set q : ℝ := (qn : ℝ) with hq
  have hq0 : 0 < q := by rw [hq]; exact_mod_cast (by omega : 0 < qn)
  have hD0 : (a.D : ℝ) ≠ 0 := by have : (0:ℝ) < a.D := by exact_mod_cast (by omega : 0 < a.D)
                                 exact this.ne'
  obtain ⟨B, hB, hBL⟩ := P24Lat.exists_basis a.D (by omega) a.H
  set yv : E a.m := WithLp.toLp 2 (fun k => if k = i then 1/q else 0) with hyv
  obtain ⟨w, hwdual, hwdist⟩ := lemma_23 B hB yv
  rw [hBL] at hwdual hwdist
  have h22 := lemma_22 a.D (by omega) (by omega : 1 ≤ a.m) (by omega : 1 ≤ a.r) a.H
  have hmemimg : (a.D:ℝ) • w ∈ (fun w : E a.m => (a.D : ℝ) • w) ''
      (RegevLWE.GaussConv.dual (congruenceLattice a.D a.H) : Set (E a.m)) := ⟨w, hwdual, rfl⟩
  rw [h22] at hmemimg
  obtain ⟨z, u, hzu⟩ := hmemimg
  have hwk : ∀ k, w k = (∑ s, (a.H s k : ℝ) * z s) / a.D + u k := by
    intro k
    have h1 := congrArg (fun v : E a.m => v k) hzu
    simp only [PiLp.smul_apply, smul_eq_mul] at h1
    push_cast at h1
    field_simp
    linarith
  obtain ⟨h21a, ⟨zeta, hzeta⟩, -⟩ := lemma_21_core a ha
  obtain ⟨hValid, hfree, hch⟩ := residueSystem_structure a ha
  have hn : ∀ j', ∃ n : ℤ, j' < a.p.length →
      ((a.iota j' : ℕ) : ℤ) - (if j' = j then 1 else 0) = (qn : ℤ) * n := by
    intro j'
    by_cases h : j' < a.p.length
    · obtain ⟨n, hn⟩ := P24B.iota_cong a ha hj h
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose nf hnf using hn
  set K : ℝ := ∑ s, (z s : ℝ) * a.d s / a.D with hK
  set G : (Fin (residueSystem a).model.dim → ℝ) → ℝ := fun y =>
    ∑ k, w k * residueC a y k - residueC a y i / q +
      ∑ v ∈ Finset.range qn, ((v:ℝ)/q) * coord y (a.freeID i.val j v) - K with hG
  set T3 : (Fin (residueSystem a).model.dim → ℝ) → ℝ := fun y =>
    ∑ j' ∈ Finset.range a.p.length, ∑ v ∈ Finset.range a.p[j']!,
        ((nf j' * v : ℤ) : ℝ) * coord y (a.freeID i.val j' v) with hT3
  have hPiq : (a.prod : ℝ) = q * ((a.prod / qn : ℕ) : ℝ) := by
    rw [hq]
    exact_mod_cast (Nat.mul_div_cancel' (P24B.dvd_prod a hj)).symm
  have hGint : IsIntLinOn (residuePoly a) G := by
    have h1 : IsIntLinOn (residuePoly a) (fun y =>
        ((∑ s, (z s : ℝ) * evalLinear (zeta s) y + ∑ k, (u k : ℝ) * residueC a y k) - T3 y) +
          (((a.prod / qn : ℕ) : ℤ) : ℝ) * evalLinear ((residueSystem a).kappa[i.val]!) y) := by
      refine ((IsIntLinOn.add ?_ ?_).sub ?_).add ?_
      · exact IsIntLinOn.finset_sum _ _ (fun s _ => (IsIntLinOn.evalLinear _).zsmul _)
      · exact IsIntLinOn.finset_sum _ _ (fun k _ => (residueC_intLin a k).zsmul _)
      · exact IsIntLinOn.finset_sum _ _ (fun j' _ => IsIntLinOn.finset_sum _ _
          (fun v _ => (IsIntLinOn.coord _).zsmul _))
      · exact (IsIntLinOn.evalLinear _).zsmul _
    refine h1.congr (fun y hy => ?_)
    have hC := (h21a y hy i).1
    have hV := V_eq a ha i hj nf (fun j' hj' => hnf j' hj') y
    have hW := wc_eq (fun k => w k) (fun k => residueC a y k) (fun k => (u k : ℝ))
      (fun s => (z s : ℝ)) (fun s => (a.d s : ℝ)) (fun s => evalLinear (zeta s) y)
      (fun s k => (a.H s k : ℝ)) (a.D : ℝ) hwk (fun s => hzeta y hy s)
    simp only at hW
    have hV' := hV
    rw [← hqn, ← hq] at hV'
    have e2 : ∑ v ∈ Finset.range qn, ((v:ℝ)/q) * coord y (a.freeID i.val j v) =
        (∑ v ∈ Finset.range qn, (v:ℝ) * coord y (a.freeID i.val j v)) / q := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun v _ => by ring)
    have e3 : ∀ A B N κ : ℝ, (A + q * B - q * N * κ) / q = A / q + B - N * κ := by
      intro A B N κ; field_simp
    show (∑ k, w k * residueC a y k - residueC a y i / q +
      ∑ v ∈ Finset.range qn, ((v:ℝ)/q) * coord y (a.freeID i.val j v) - K) = _
    rw [hC, hV', hPiq, e2, e3]
    simp only [Int.cast_natCast]
    linarith [hW, hK]
  have hyvk : ∀ k, yv k = if k = i then 1/q else 0 := by intro k; simp [hyv]
  have hS0 : ∀ y, ∑ k, w k * residueC a y k - residueC a y i / q = ∑ k, (w k - yv k) * residueC a y k := by
    intro y
    simp only [sub_mul, Finset.sum_sub_distrib, hyvk, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  refine ⟨fun l y => ∑ v ∈ Finset.range qn, P24D.gf l v * coord y (a.freeID i.val j v) + G y,
    (1 - 1/q) + ((2:ℝ)^a.h - 1) * ∑ k, |w k - yv k|, ?_, ?_, ?_, ?_⟩
  · 
    set S := ∑ k, |w k - yv k| with hS
    set lam := RegevLWE.SmoothingLB.lambda1 (congruenceLattice a.D a.H) with hlam
    set A : ℝ := (a.m : ℝ) ^ (3/2 : ℝ) with hA
    have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
    have hMh : (1:ℝ) ≤ (2:ℝ)^a.h - 1 := by
      have : (2:ℝ) ≤ 2^a.h := by
        calc (2:ℝ) = 2^1 := by norm_num
          _ ≤ 2^a.h := pow_le_pow_right₀ (by norm_num) hh
      linarith
    have hpq : q ≤ (a.pmax : ℝ) := by rw [hq]; exact_mod_cast P24B.le_pmax a hj
    have hthin' : A * a.pmax * ((2:ℝ)^a.h - 1) / 2 < lam := hthin
    have hlam0 : 0 < lam := by
      have : 0 ≤ A * a.pmax * ((2:ℝ)^a.h - 1) / 2 := by
        have : (0:ℝ) ≤ a.pmax := by positivity
        positivity
      linarith
    have hS1 : S * (2 * lam) ≤ A := by
      have := hwdist
      rw [le_div_iff₀ (by positivity)] at this
      exact this
    have hS0' : 0 ≤ S := Finset.sum_nonneg (fun k _ => abs_nonneg _)
    have h2 : A * q * ((2:ℝ)^a.h - 1) < 2 * lam := by
      have : A * q * ((2:ℝ)^a.h - 1) ≤ A * a.pmax * ((2:ℝ)^a.h - 1) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left hpq hA0
      linarith
    have h3 : ((2:ℝ)^a.h - 1) * S * q * (2 * lam) < 2 * lam := by
      have : ((2:ℝ)^a.h - 1) * S * q * (2 * lam) = (((2:ℝ)^a.h - 1) * q) * (S * (2 * lam)) := by ring
      rw [this]
      calc (((2:ℝ)^a.h - 1) * q) * (S * (2 * lam)) ≤ (((2:ℝ)^a.h - 1) * q) * A :=
            mul_le_mul_of_nonneg_left hS1 (by positivity)
        _ = A * q * ((2:ℝ)^a.h - 1) := by ring
        _ < 2 * lam := h2
    have h4 : ((2:ℝ)^a.h - 1) * S * q < 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc (le_of_lt (by positivity : (0:ℝ) < 2 * lam))
      linarith
    have h5 : ((2:ℝ)^a.h - 1) * S < 1 / q := by
      rw [lt_div_iff₀ hq0]; exact h4
    linarith
  · intro l
    refine (IsIntLinOn.finset_sum _ _ (fun v _ => ?_)).add hGint
    exact ((IsIntLinOn.coord (a.freeID i.val j v)).zsmul (if v < l then 0 else -1)).congr
      (fun y _ => by unfold P24D.gf; split_ifs <;> simp)
  · intro l y hy y' hy'
    have hF : ∀ x, ∑ v ∈ Finset.range qn, P24D.gf l v * coord x (a.freeID i.val j v) + G x =
        (∑ v ∈ Finset.range qn, (P24D.gf l v + (v:ℝ)/q) * coord x (a.freeID i.val j v)) +
          ∑ k, (w k - yv k) * residueC a x k - K := by
      intro x
      simp only [hG]
      rw [← hS0 x]
      simp only [add_mul, Finset.sum_add_distrib]
      ring
    simp only
    rw [hF y, hF y']
    have hs := P24D.simplex_width qn l (by omega) (fun v => coord y (a.freeID i.val j v))
      (fun v => coord y' (a.freeID i.val j v)) (fun v => (P24C.poly_box hy _).1)
      (fun v => (P24C.poly_box hy' _).1) (P24C.choice_sum a hch hy i.isLt hj)
      (P24C.choice_sum a hch hy' i.isLt hj)
    have hb := P24D.box_width (fun k => w k - yv k) (fun k => residueC a y k) (fun k => residueC a y' k)
      ((2:ℝ)^a.h - 1) (fun k => ⟨(h21a y hy k).2.1, (h21a y hy k).2.2⟩)
      (fun k => ⟨(h21a y' hy' k).2.1, (h21a y' hy' k).2.2⟩)
    simp only at hs hb
    linarith
  · intro l hl y
    simp only
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul, P24D.gf_diff, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hl)]
end P24E
open scoped BigOperators
open Matrix CombOpt.ChvatalRank ChvatalOneHard398.SAT P24A
namespace P24F
theorem main (a : Params) (ha : a.Valid) (hthin : IsThin a) : hereditaryRankOne (residuePoly a) := by
  intro R hR hRP
  obtain ⟨hValid, hfree, hch⟩ := residueSystem_structure a ha
  apply Set.Subset.antisymm
  · intro x hx
    have hxR := hx.1
    have hxP : x ∈ residuePoly a := hRP hxR
    have hcoord : ∀ u : Fin (residueSystem a).model.free, ∃ z : ℤ, coord x u.val = z := by
      intro u
      have hu : u.val < a.m * a.p.sum := hfree ▸ u.isLt
      obtain ⟨i, hi, j, hj, l, hl, heq⟩ := P24B.decomp_free a hu
      obtain ⟨F, θ, hθ, hint, hwid, hdiff⟩ := P24E.key a ha hthin ⟨i, hi⟩ hj
      have hk : ∀ l', ∃ k : ℤ, F l' x = k := by
        intro l'
        obtain ⟨c, hc⟩ := hint l'
        obtain ⟨k, hk⟩ := P24A.cg_integral R c θ hθ (fun y hy y' hy' => by
          rw [← hc y (hRP hy), ← hc y' (hRP hy')]; exact hwid l' y (hRP hy) y' (hRP hy')) hx
        exact ⟨k, by rw [hc x hxP, hk]⟩
      obtain ⟨k1, hk1⟩ := hk (l+1)
      obtain ⟨k0, hk0⟩ := hk l
      refine ⟨k1 - k0, ?_⟩
      rw [heq, ← hdiff l hl x, hk1, hk0]
      push_cast; ring
    have hint := ((lemma_19 _ hValid).2 x hxP hcoord).1
    exact subset_convexHull ℝ _ ⟨hxR, hint⟩
  · exact P24A.hull_sub_closure R hR
end P24F
theorem solution (a : ChvatalOneHard398.SAT.Params) (ha : a.Valid) (hthin : ChvatalOneHard398.SAT.IsThin a) :
    ChvatalOneHard398.SAT.hereditaryRankOne (ChvatalOneHard398.SAT.residuePoly a) :=
  P24F.main a ha hthin
