-- Prove2me | solution 1 for RandQLDPCGV.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:51:53.575993+00:00
-- url     : https://prove2.me/submissions/768750ac-28b3-4d6c-b59d-5babf2c9cec4

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

open RandQLDPCGV
namespace P32

variable {p : ℕ}

lemma symp_apply {ι : Type*} [Fintype ι] (v w : QV p ι) :
    symp v w = ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1) := rfl

lemma symp_antisymm {ι : Type*} [Fintype ι] (v w : QV p ι) : symp v w = - symp w v := by
  rw [symp_apply, symp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma symp_self {ι : Type*} [Fintype ι] (v : QV p ι) : symp v v = 0 := by
  rw [symp_apply]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma symp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : QV p ι) (i : ι)
    (x : ZMod p × ZMod p) : symp v (Pi.single i x) = (v i).1 * x.2 - (v i).2 * x.1 := by
  rw [symp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma symp_left {ι : Type*} [Fintype ι] (v : QV p ι) (hv : ∀ w, symp v w = 0) : v = 0 := by
  classical
  funext i
  have h1 := hv (Pi.single i (0, 1))
  have h2 := hv (Pi.single i (1, 0))
  rw [symp_single] at h1 h2
  simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
  ext
  · simpa using h1
  · simpa using h2

lemma symp_right {ι : Type*} [Fintype ι] (w : QV p ι) (hw : ∀ v, symp v w = 0) : w = 0 := by
  apply symp_left w
  intro v
  rw [symp_antisymm, hw v, neg_zero]

lemma mem_sympPerp {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    v ∈ sympPerp L ↔ ∀ u ∈ L, symp u v = 0 := Iff.rfl

lemma symp_blocks {κ ν : Type*} [Fintype κ] [Fintype ν] (w z : QV p (κ × ν)) :
    symp w z = ∑ i, symp (block w i) (block z i) := by
  rw [symp_apply, Fintype.sum_prod_type]
  rfl

lemma block_Phi {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    (φ : κ → (QV p μ →ₗ[ZMod p] QV p ν)) (u : QV p (κ × μ)) (i : κ) :
    block (PhiMap φ u) i = φ i (block u i) := by
  funext t
  simp [PhiMap, block, blockMap]
  rfl

lemma symplectic_injective {μ : Type*} [Fintype μ] (φ : QV p μ →ₗ[ZMod p] QV p μ)
    (hφ : IsSymplectic φ) : Function.Injective φ := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  apply symp_right y
  intro u
  rw [← hφ u y, hy, map_zero]

lemma symplectic_comp {μ : Type*} [Fintype μ] (φ ψ : QV p μ →ₗ[ZMod p] QV p μ)
    (hφ : IsSymplectic φ) (hψ : IsSymplectic ψ) : IsSymplectic (ψ ∘ₗ φ) := by
  intro u v
  simp only [LinearMap.comp_apply]
  rw [hψ, hφ]

/-- The symplectic transvection `x ↦ x + c ⟨w, x⟩ w`. -/
noncomputable def tv {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) :
    QV p μ →ₗ[ZMod p] QV p μ :=
  LinearMap.id + (c • (symp w : QV p μ →ₗ[ZMod p] ZMod p)).smulRight w

lemma tv_apply {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) (x : QV p μ) :
    tv w c x = x + (c * symp w x) • w := by
  simp [tv, LinearMap.smulRight_apply]

lemma tv_symplectic {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) : IsSymplectic (tv w c) := by
  intro x y
  rw [tv_apply, tv_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [symp_self w, symp_antisymm x w]
  ring

/-- The symplectic group acts transitively on nonzero vectors. -/
lemma exists_symplectic {μ : Type*} [Fintype μ] [Fact p.Prime] (u v : QV p μ) (hu : u ≠ 0)
    (hv : v ≠ 0) : ∃ ψ : QV p μ →ₗ[ZMod p] QV p μ, IsSymplectic ψ ∧ ψ u = v := by
  -- one transvection when `⟨u, v⟩ ≠ 0`
  have one : ∀ a b : QV p μ, symp a b ≠ 0 →
      ∃ ψ : QV p μ →ₗ[ZMod p] QV p μ, IsSymplectic ψ ∧ ψ a = b := by
    intro a b hab
    refine ⟨tv (b - a) (-(symp a b)⁻¹), tv_symplectic _ _, ?_⟩
    rw [tv_apply]
    have e1 : symp (b - a) a = - symp a b := by
      rw [map_sub, LinearMap.sub_apply, symp_self, sub_zero, symp_antisymm]
    rw [e1]
    have e2 : -(symp a b)⁻¹ * -symp a b = 1 := by
      rw [neg_mul_neg, inv_mul_cancel₀ hab]
    rw [e2, one_smul]
    abel
  by_cases huv : symp u v = 0
  · -- go through an intermediate vector
    obtain ⟨x1, hx1⟩ : ∃ x, symp u x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (symp_left u h)
    obtain ⟨x2, hx2⟩ : ∃ x, symp v x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (symp_left v h)
    obtain ⟨x, hux, hvx⟩ : ∃ x, symp u x ≠ 0 ∧ symp v x ≠ 0 := by
      by_cases h1 : symp v x1 = 0
      · by_cases h2 : symp u x2 = 0
        · refine ⟨x1 + x2, ?_, ?_⟩
          · rw [map_add, h2, add_zero]
            exact hx1
          · rw [map_add, h1, zero_add]
            exact hx2
        · exact ⟨x2, h2, hx2⟩
      · exact ⟨x1, hx1, h1⟩
    obtain ⟨ψ1, hψ1, h1⟩ := one u x hux
    have hxv : symp x v ≠ 0 := by
      rw [symp_antisymm]
      exact neg_ne_zero.mpr hvx
    obtain ⟨ψ2, hψ2, h2⟩ := one x v hxv
    refine ⟨ψ2 ∘ₗ ψ1, symplectic_comp ψ1 ψ2 hψ1 hψ2, ?_⟩
    simp [h1, h2]
  · exact one u v huv

end P32

/-- Proposition 3.2 (arXiv:2610.02648v1, p. 10): under Random Model 1, for a fixed
`z ∈ F_p^{2mn}` with block support `S`,
`Pr_Φ[z ∈ L_con^{⊥sym} \ L_con] = (p^{2m} − 1)^{−|S|} · A_S(L_out^{⊥sym} \ L_out)`. -/
theorem solution {p : ℕ} [Fact p.Prime] {n m : ℕ}
    (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hLout : IsIsotropic Lout)
    (z : QV p (Fin n × Fin m)) :
    unifProb (model1Space p (Fin n) (Fin m)) (fun Φ => z ∈ logicals (model1Code Lout Φ)) =
      ((p : ℝ) ^ (2 * m) - 1) ^ (-((blockSupp z).card : ℤ)) *
        (countSupp (logicals Lout) (blockSupp z) : ℝ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI hfin : Finite (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)) := Fintype.ofFinite _
  set SpF : Finset (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)) :=
    Finset.univ.filter fun φ => IsSymplectic φ with hSpF
  set St : QV p (Fin m) → QV p (Fin m) → Finset (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)) :=
    fun a b => SpF.filter fun φ => φ a = b with hSt
  have hid : LinearMap.id ∈ SpF := by
    simp only [hSpF, Finset.mem_filter, Finset.mem_univ, true_and]
    intro u v
    rfl
  have hSpos : 0 < SpF.card := Finset.card_pos.mpr ⟨_, hid⟩
  have hSt00 : St 0 0 = SpF := by
    ext φ
    simp [hSt]
  have hSt_mis : ∀ a b : QV p (Fin m), (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) → St a b = ∅ := by
    intro a b hab
    apply Finset.eq_empty_of_forall_notMem
    intro φ hφ
    simp only [hSt, hSpF, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · apply hb
      rw [← hφ.2, ha, map_zero]
    · apply ha
      apply P32.symplectic_injective φ hφ.1
      rw [hφ.2, hb, map_zero]
  have hSt_le : ∀ a b b' : QV p (Fin m), b ≠ 0 → b' ≠ 0 → (St a b).card ≤ (St a b').card := by
    intro a b b' hb hb'
    obtain ⟨ψ, hψ, hψb⟩ := P32.exists_symplectic b b' hb hb'
    apply Finset.card_le_card_of_injOn (fun φ => ψ ∘ₗ φ)
    · intro φ hφ
      simp only [hSt, hSpF, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hφ ⊢
      refine ⟨P32.symplectic_comp φ ψ hφ.1 hψ, ?_⟩
      simp [hφ.2, hψb]
    · intro φ1 _ φ2 _ h
      apply LinearMap.ext
      intro x
      exact P32.symplectic_injective ψ hψ (LinearMap.congr_fun h x)
  have hcardV : (Finset.univ.filter fun b : QV p (Fin m) => b ≠ 0).card = p ^ (2 * m) - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    congr 1
    simp [QV, Fintype.card_fun, Fintype.card_prod, ZMod.card]
    ring
  have hcount : ∀ a b : QV p (Fin m), a ≠ 0 → b ≠ 0 →
      ((St a b).card : ℝ) * ((p : ℝ) ^ (2 * m) - 1) = SpF.card := by
    intro a b ha hb
    have hpart : SpF = (Finset.univ.filter (fun c : QV p (Fin m) => c ≠ 0)).biUnion
        (fun c => St a c) := by
      ext φ
      simp only [hSt, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hφ
        refine ⟨φ a, ?_, hφ, rfl⟩
        intro h0
        apply ha
        have hs : IsSymplectic φ := by simpa [hSpF] using hφ
        apply P32.symplectic_injective φ hs
        rw [h0, map_zero]
      · rintro ⟨c, _, hφ, _⟩
        exact hφ
    have hdisj : ((Finset.univ.filter (fun c : QV p (Fin m) => c ≠ 0)) : Set (QV p (Fin m))).PairwiseDisjoint
        (fun c => St a c) := by
      intro c _ c' _ hcc'
      rw [Function.onFun, Finset.disjoint_left]
      intro φ h1 h2
      simp only [hSt, Finset.mem_filter] at h1 h2
      exact hcc' (h1.2.symm.trans h2.2)
    have hc := Finset.card_biUnion hdisj
    rw [← hpart] at hc
    have hall : ∀ c ∈ Finset.univ.filter (fun c : QV p (Fin m) => c ≠ 0),
        (St a c).card = (St a b).card := by
      intro c hc'
      have hc0 : c ≠ 0 := by simpa using hc'
      exact le_antisymm (hSt_le a c b hc0 hb) (hSt_le a b c hb hc0)
    rw [Finset.sum_congr rfl hall, Finset.sum_const, hcardV, smul_eq_mul] at hc
    have hp1 : 1 ≤ p ^ (2 * m) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    rw [hc]
    push_cast [Nat.cast_sub hp1]
    ring
  -- the code map `Φ`
  have hPhi_symp : ∀ Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)),
      (∀ i, IsSymplectic (Φ i)) → ∀ u v, symp (PhiMap Φ u) (PhiMap Φ v) = symp u v := by
    intro Φ hΦ u v
    rw [P32.symp_blocks, P32.symp_blocks]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P32.block_Phi, P32.block_Phi, hΦ i]
  have hPhi_eq : ∀ (Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) (y w : QV p (Fin n × Fin m)),
      PhiMap Φ y = w ↔ ∀ i, Φ i (block y i) = block w i := by
    intro Φ y w
    constructor
    · intro h i
      rw [← P32.block_Phi, h]
    · intro h
      funext iℓ
      obtain ⟨i, ℓ⟩ := iℓ
      have := congrFun (h i) ℓ
      rw [← P32.block_Phi] at this
      exact this
  have hPhi_inj : ∀ Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)),
      (∀ i, IsSymplectic (Φ i)) → Function.Injective (PhiMap Φ) := by
    intro Φ hΦ u v h
    funext iℓ
    obtain ⟨i, ℓ⟩ := iℓ
    have h1 := congrArg (fun w => block w i) h
    simp only [P32.block_Phi] at h1
    exact congrFun (P32.symplectic_injective _ (hΦ i) h1) ℓ
  have hPhi_surj : ∀ Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)),
      (∀ i, IsSymplectic (Φ i)) → Function.Surjective (PhiMap Φ) := by
    intro Φ hΦ w
    have hs : ∀ i, Function.Surjective (Φ i) := fun i =>
      LinearMap.injective_iff_surjective.mp (P32.symplectic_injective _ (hΦ i))
    choose g hg using fun i => hs i (block w i)
    refine ⟨fun iℓ => g iℓ.1 iℓ.2, (hPhi_eq Φ _ w).mpr fun i => ?_⟩
    rw [← hg i]
    rfl
  have hevent : ∀ Φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)), (∀ i, IsSymplectic (Φ i)) →
      (z ∈ logicals (model1Code Lout Φ) ↔ ∃ y ∈ logicals Lout, ∀ i, Φ i (block y i) = block z i) := by
    intro Φ hΦ
    constructor
    · rintro ⟨hz1, hz2⟩
      obtain ⟨y, rfl⟩ := hPhi_surj Φ hΦ z
      refine ⟨y, ⟨?_, ?_⟩, (hPhi_eq Φ y _).mp rfl⟩
      · rw [P32.mem_sympPerp]
        intro u hu
        rw [← hPhi_symp Φ hΦ u y]
        exact (P32.mem_sympPerp _ _).mp hz1 _ (Submodule.mem_map_of_mem hu)
      · intro hyL
        exact hz2 (Submodule.mem_map_of_mem hyL)
    · rintro ⟨y, ⟨hy1, hy2⟩, hyz⟩
      have hz : PhiMap Φ y = z := (hPhi_eq Φ y z).mpr hyz
      subst hz
      refine ⟨?_, ?_⟩
      · rw [P32.mem_sympPerp]
        intro w hw
        obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
        rw [hPhi_symp Φ hΦ u y]
        exact (P32.mem_sympPerp _ _).mp hy1 u hu
      · intro hmem
        obtain ⟨u, hu, hEq⟩ := Submodule.mem_map.mp hmem
        rw [hPhi_inj Φ hΦ hEq] at hu
        exact hy2 hu
  -- the sample space and the event as finsets
  set Y : Finset (QV p (Fin n × Fin m)) := Finset.univ.filter (· ∈ logicals Lout) with hY
  have hS : model1Space p (Fin n) (Fin m) = ↑(Fintype.piFinset fun _ : Fin n => SpF) := by
    ext Φ
    simp [model1Space, Fintype.mem_piFinset, hSpF]
  have hE : {Φ | Φ ∈ model1Space p (Fin n) (Fin m) ∧ z ∈ logicals (model1Code Lout Φ)}
      = ↑(Y.biUnion fun y => Fintype.piFinset fun i => St (block y i) (block z i)) := by
    ext Φ
    simp only [Set.mem_setOf_eq, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
      Fintype.mem_piFinset, hY, Finset.mem_filter, Finset.mem_univ, true_and, hSt, hSpF,
      exists_prop, model1Space]
    constructor
    · rintro ⟨hΦ, hz⟩
      obtain ⟨y, hy, hyz⟩ := (hevent Φ hΦ).mp hz
      exact ⟨y, hy, fun i => ⟨hΦ i, hyz i⟩⟩
    · rintro ⟨y, hy, h⟩
      have hΦ : ∀ i, IsSymplectic (Φ i) := fun i => (h i).1
      exact ⟨hΦ, (hevent Φ hΦ).mpr ⟨y, hy, fun i => (h i).2⟩⟩
  have hdisj : (Y : Set (QV p (Fin n × Fin m))).PairwiseDisjoint
      (fun y => Fintype.piFinset fun i => St (block y i) (block z i)) := by
    intro y _ y' _ hyy'
    rw [Function.onFun, Finset.disjoint_left]
    intro Φ h1 h2
    rw [Fintype.mem_piFinset] at h1 h2
    simp only [hSt, hSpF, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hΦ : ∀ i, IsSymplectic (Φ i) := fun i => (h1 i).1
    apply hyy'
    apply hPhi_inj Φ hΦ
    rw [(hPhi_eq Φ y _).mpr (fun i => (h1 i).2), (hPhi_eq Φ y' _).mpr (fun i => (h2 i).2)]
  unfold unifProb
  rw [hE, hS, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_biUnion hdisj,
    Fintype.card_piFinset]
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- evaluate each product
  set S := blockSupp z with hSdef
  set q : ℝ := (p : ℝ) ^ (2 * m) - 1 with hq
  have hblockz : ∀ i, block z i = 0 ↔ i ∉ S := by
    intro i
    simp [hSdef, blockSupp]
  have hterm : ∀ y ∈ Y, (∏ i, ((St (block y i) (block z i)).card : ℝ))
      = if blockSupp y = S then (SpF.card : ℝ) ^ n * (q ^ S.card)⁻¹ else 0 := by
    intro y _
    have hblocky : ∀ i, block y i = 0 ↔ i ∉ blockSupp y := by
      intro i
      simp [blockSupp]
    split_ifs with hys
    · have hc : ∀ i, ((St (block y i) (block z i)).card : ℝ)
          = (SpF.card : ℝ) * (if i ∈ S then q⁻¹ else 1) := by
        intro i
        by_cases hi : i ∈ S
        · have hzi : block z i ≠ 0 := fun h => ((hblockz i).mp h) hi
          have hyi : block y i ≠ 0 := by
            intro h
            have := (hblocky i).mp h
            rw [hys] at this
            exact this hi
          rw [if_pos hi]
          have h1 := hcount (block y i) (block z i) hyi hzi
          have hqpos : q ≠ 0 := by
            intro hq0
            rw [hq0, mul_zero] at h1
            have : (0 : ℝ) < SpF.card := by exact_mod_cast hSpos
            linarith
          field_simp
          linarith
        · have hzi : block z i = 0 := (hblockz i).mpr hi
          have hyi : block y i = 0 := (hblocky i).mpr (by rw [hys]; exact hi)
          rw [if_neg hi, hzi, hyi, hSt00, mul_one]
      rw [Finset.prod_congr rfl (fun i _ => hc i), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      congr 1
      have : (Finset.univ.filter fun i => i ∈ S) = S := by
        ext i
        simp
      rw [this, inv_pow]
    · obtain ⟨i, hi⟩ : ∃ i, (i ∈ blockSupp y) ≠ (i ∈ S) := by
        by_contra hcon
        push_neg at hcon
        apply hys
        ext i
        exact (hcon i) ▸ Iff.rfl
      have hz0 : St (block y i) (block z i) = ∅ := by
        apply hSt_mis
        by_cases hiy : i ∈ blockSupp y
        · have hiz : i ∉ S := fun h => hi (by simp [hiy, h])
          right
          exact ⟨fun h => ((hblocky i).mp h) hiy, (hblockz i).mpr hiz⟩
        · have hiz : i ∈ S := by
            by_contra h
            exact hi (by simp [hiy, h])
          left
          exact ⟨(hblocky i).mpr hiy, fun h => ((hblockz i).mp h) hiz⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hz0, Finset.card_empty, Nat.cast_zero]
  push_cast
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hcs : countSupp (logicals Lout) S = (Y.filter fun y => blockSupp y = S).card := by
    unfold countSupp
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [hY]
  rw [hcs, zpow_neg, zpow_natCast]
  have hSp : (0 : ℝ) < (SpF.card : ℝ) ^ n := by
    have : (0 : ℝ) < SpF.card := by exact_mod_cast hSpos
    positivity
  field_simp
