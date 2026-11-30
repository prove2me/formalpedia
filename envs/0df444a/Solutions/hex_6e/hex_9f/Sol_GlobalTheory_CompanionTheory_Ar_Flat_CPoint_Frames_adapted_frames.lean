-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames.adapted_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:42:42.934522+00:00
-- url     : https://prove2.me/submissions/ca29f35a-84f1-4888-afea-d70ba064ffe9

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_60.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigProjMemOfFree
import Definitions.hex_5c.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeEigenDecompositionLocal
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_Frames_exists_frame
import Theorems.hex_07.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_Frames_fst_eigProj
import Theorems.hex_49.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_Frames_comp_eigProj
import Theorems.hex_13.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_Frames_exists_dualFrame
import Theorems.hex_49.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_eigQuot_eq_span
import Theorems.hex_14.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_linearIndependent_eigProj
import Theorems.hex_9d.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_QuotEig_eigProj_mem_of_free
import Theorems.hex_cf.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Flat_QuotEig_fst_eigProj
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (Ω Vs : Type) [Field Ω] [CharZero Ω] [AddCommGroup Vs] [Module Ω Vs]
    [FiniteDimensional Ω Vs] (ρ : 𝓞 E →+* Module.End Ω Vs) (ρH : 𝓞 E →+* Module.End Ω (Vs × Module.Dual Ω Vs))
    (bar : 𝓞 E ≃+* 𝓞 E) (R' : Subring Ω) [IsLocalRing R'] (g p q : ℕ) (ℓ : Fin g → Vs)
    (t : Fin (p + q) → Vs × Module.Dual Ω Vs) (HL : Submodule R' (Vs × Module.Dual Ω Vs)) (σ σ' : E →+* Ω),
    (∀ a y, (ρH a y).1 = ρ a y.1) → (∀ a f, ρH a (0, f) = (0, f ∘ₗ ρ (bar a))) →
    (∀ a : 𝓞 E, σ' (a : E) = σ (bar a : 𝓞 E)) → (∀ a, bar (bar a) = a) →
    (∀ e, σ e ∈ R') → (∀ e, σ' e ∈ R') →
    LinearIndependent Ω ℓ → Submodule.span Ω (Set.range ℓ) = ⊤ → HodgeAt ρH HL ℓ t →
    Module.finrank Ω (HT.eigSp ρ σ) = p → Module.finrank Ω (HT.eigSp ρ σ') = q →
    ∃ (b₁ : Fin p → Vs) (b₂ : Fin q → Vs) (u : Fin (p + q) → Vs × Module.Dual Ω Vs)
      (A : Matrix (Fin (p + q)) (Fin (p + q)) R'),
      LinearIndependent Ω b₁ ∧ Submodule.span R' (Set.range b₁) = HT.eigSub ρ σ (Submodule.span R' (Set.range ℓ)) ∧
      LinearIndependent Ω b₂ ∧ Submodule.span R' (Set.range b₂) = HT.eigSub ρ σ' (Submodule.span R' (Set.range ℓ)) ∧
      IsAdapted ρH σ b₁ b₂ u ∧ (∀ i, u i ∈ HL) ∧ IsUnit A.det ∧
      ∀ i, HT.eigProj ρH σ (t i) = ∑ j, (A i j : Ω) • u j := by
  intro E _ _ Ω Vs _ _ _ _ _ ρ ρH bar R' _ g p q ℓ t HL σ σ' hact hinr hσσ' hbar hσ hσ' hℓ hsp hH hp hq
  classical
  obtain ⟨hfree, hmap, hdual⟩ := hH
  have hstab : ∀ τ : E →+* Ω, (∀ e, τ e ∈ R') → ∀ h ∈ HL, HT.eigProj ρH τ h ∈ HL :=
    fun τ hτ h hh => QuotEig.eigProj_mem_of_free hfree τ hτ hh
  have hL : ∀ {z}, z ∈ Submodule.span R' (Set.range ℓ) ↔ ∃ h ∈ HL, h.1 = z := by
    intro z
    rw [← hmap]
    exact Iff.rfl
  have hLs : ∀ τ : E →+* Ω, (∀ e, τ e ∈ R') → ∀ z ∈ Submodule.span R' (Set.range ℓ),
      HT.eigProj ρ τ z ∈ Submodule.span R' (Set.range ℓ) := by
    intro τ hτ z hz
    obtain ⟨h, hh, rfl⟩ := hL.1 hz
    exact hL.2 ⟨_, hstab τ hτ h hh, fst_eigProj hact τ h⟩
  obtain ⟨b₁, hb₁, hs₁⟩ := exists_frame R' ℓ hℓ hsp (HT.eigProj ρ σ) (HT.eigSp ρ σ)
    (HT.LatBasic.eigProj_mem ρ σ) (fun x hx => HT.LatBasic.eigProj_of_mem hx) (hLs σ hσ) hp
  obtain ⟨b₂, hb₂, hs₂⟩ := exists_frame R' ℓ hℓ hsp (HT.eigProj ρ σ') (HT.eigSp ρ σ')
    (HT.LatBasic.eigProj_mem ρ σ') (fun x hx => HT.LatBasic.eigProj_of_mem hx) (hLs σ' hσ') hq
  have hm₁ : ∀ i, b₁ i ∈ Submodule.span R' (Set.range ℓ) ∧ b₁ i ∈ HT.eigSp ρ σ := fun i => by
    have h : b₁ i ∈ Submodule.span R' (Set.range b₁) := Submodule.subset_span ⟨i, rfl⟩
    rw [hs₁] at h
    exact h
  have hm₂ : ∀ j, b₂ j ∈ Submodule.span R' (Set.range ℓ) ∧ b₂ j ∈ HT.eigSp ρ σ' := fun j => by
    have h : b₂ j ∈ Submodule.span R' (Set.range b₂) := Submodule.subset_span ⟨j, rfl⟩
    rw [hs₂] at h
    exact h
  have hw : Submodule.span Ω (Set.range b₂) = HT.eigSp ρ σ' := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_span_eq_card hb₂, hq, Fintype.card_fin])
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (hm₂ j).2
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_dualFrame hb₂ hw
  choose h₁ hh₁ he₁ using fun i => hL.1 (hm₁ i).1
  have hfint : ∀ j, ∀ z ∈ Submodule.span R' (Set.range ℓ), f j z ∈ R' := by
    intro j z hz
    have h1 : HT.eigProj ρ σ' z ∈ Submodule.span R' (Set.range b₂) := by
      rw [hs₂]
      exact ⟨hLs σ' hσ' z hz, HT.LatBasic.eigProj_mem ρ σ' z⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R').1 h1
    have h2 := LinearMap.congr_fun (hf3 j) z
    rw [LinearMap.comp_apply, ← hc, map_sum] at h2
    have h3 : f j z = c j := by
      rw [← h2]
      simp [Subring.smul_def, hf2]
    rw [h3]
    exact (c j).2
  let u : Fin (p + q) → Vs × Module.Dual Ω Vs :=
    Fin.addCases (fun i => HT.eigProj ρH σ (h₁ i)) (fun j => ((0 : Vs), f j))
  have hul : ∀ i, u (Fin.castAdd q i) = HT.eigProj ρH σ (h₁ i) := fun i => by simp [u]
  have hur : ∀ j, u (Fin.natAdd p j) = ((0 : Vs), f j) := fun j => by simp [u]
  have hu1 : ∀ i, (u (Fin.castAdd q i)).1 = b₁ i := fun i => by
    rw [hul, fst_eigProj hact, he₁]
    exact HT.LatBasic.eigProj_of_mem (hm₁ i).2
  have hueig : ∀ i, u i ∈ HT.eigSp ρH σ := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      rw [hul]
      exact HT.LatBasic.eigProj_mem _ _ _
    | right j =>
      rw [hur, HT.LatBasic.mem_eigSp]
      intro a
      have h1 := hf4 j (bar a)
      rw [hσσ', hbar] at h1
      rw [hinr, h1]
      simp
  have huHL : ∀ i, u i ∈ HL := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      rw [hul]
      exact hstab σ hσ _ (hh₁ i)
    | right j =>
      rw [hur]
      exact (hdual _).2 (hfint j)
  have hgen : ∀ y ∈ HL, y ∈ HT.eigSp ρH σ → ∃ c : Fin (p + q) → R', y = ∑ i, (c i : Ω) • u i := by
    intro y hy hye
    have hy1 : y.1 ∈ Submodule.span R' (Set.range b₁) := by
      rw [hs₁]
      refine ⟨hL.2 ⟨y, hy, rfl⟩, HT.LatBasic.mem_eigSp.2 fun a => ?_⟩
      rw [← hact, HT.LatBasic.mem_eigSp.1 hye a]
      rfl
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R').1 hy1
    obtain ⟨w, hw0⟩ : ∃ w, w = y - ∑ i, (c i : Ω) • u (Fin.castAdd q i) := ⟨_, rfl⟩
    have hwH : w ∈ HL := by
      rw [hw0]
      exact HL.sub_mem hy (HL.sum_mem fun i _ => HL.smul_mem (c i) (huHL _))
    have hwe : w ∈ HT.eigSp ρH σ := by
      rw [hw0]
      exact Submodule.sub_mem _ hye (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hueig _))
    have hw1 : w.1 = 0 := by
      rw [hw0, Prod.fst_sub, Prod.fst_sum, sub_eq_zero, ← hc]
      simp [hu1, Subring.smul_def]
    have hwz : ((0 : Vs), w.2) = w := Prod.ext hw1.symm rfl
    have hw2 : ∀ z ∈ Submodule.span R' (Set.range ℓ), w.2 z ∈ R' := (hdual _).1 (hwz ▸ hwH)
    have hcomp : w.2 ∘ₗ HT.eigProj ρ σ' = w.2 := comp_eigProj hinr hσσ' hbar (hwz.symm ▸ hwe)
    have hd : w.2 = ∑ j, w.2 (b₂ j) • f j := by
      ext x
      have h1 := LinearMap.congr_fun hcomp x
      rw [LinearMap.comp_apply, hf1, map_sum] at h1
      rw [← h1]
      simp [LinearMap.sum_apply, mul_comm]
    refine ⟨Fin.addCases c (fun j => ⟨w.2 (b₂ j), hw2 _ (hm₂ j).1⟩), ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, hur]
    have e2 : ∑ j, (w.2 (b₂ j)) • (((0 : Vs), f j) : Vs × Module.Dual Ω Vs) = w := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, hw1]
      · rw [Prod.snd_sum]
        simpa using hd.symm
    rw [e2, hw0]
    abel
  have hqt := HodgeDeterminantLattice.eigQuot_eq_span (A := R') σ hfree (fun a => ⟨⟨_, hσ _⟩, rfl⟩)
  have hT : ∀ i, HT.eigProj ρH σ (t i) ∈ HL := fun i => by
    have h1 : HT.eigProj ρH σ (t i) ∈ HT.eigQuot ρH σ HL := by
      rw [hqt]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨y, hy, e⟩ := h1
    rw [← e]
    exact hstab σ hσ y hy
  choose A hA using fun i => hgen _ (hT i) (HT.LatBasic.eigProj_mem _ _ _)
  have hB : ∀ j, ∃ c : Fin (p + q) → R', ∑ k, c k • HT.eigProj ρH σ (t k) = u j := fun j => by
    have h1 : u j ∈ HT.eigQuot ρH σ HL := ⟨u j, huHL j, HT.LatBasic.eigProj_of_mem (hueig j)⟩
    rw [hqt] at h1
    exact (Submodule.mem_span_range_iff_exists_fun R').1 h1
  choose B hB using hB
  let AΩ : Matrix (Fin (p + q)) (Fin (p + q)) Ω := Matrix.of fun i j => (A i j : Ω)
  let BΩ : Matrix (Fin (p + q)) (Fin (p + q)) Ω := Matrix.of fun i j => (B i j : Ω)
  have key : AΩ * BΩ = 1 := by
    ext i k
    have h1 := HodgeDeterminantLattice.sum_smul_sum AΩ BΩ (fun k => HT.eigProj ρH σ (t k)) i
    have h2 : ∑ j, AΩ i j • ∑ k, BΩ j k • HT.eigProj ρH σ (t k) = HT.eigProj ρH σ (t i) := by
      rw [hA i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hB j]
      rfl
    have h3 : ∑ k, ((AΩ * BΩ) i k - (1 : Matrix (Fin (p + q)) (Fin (p + q)) Ω) i k) •
        HT.eigProj ρH σ (t k) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← h1, h2, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (HodgeDeterminantLattice.linearIndependent_eigProj σ hfree) _ h3 k)
  have hAB : Matrix.of A * Matrix.of B = 1 := by
    ext i k
    have h1 := congrFun (congrFun key i) k
    simpa [Matrix.mul_apply, Matrix.one_apply, AΩ, BΩ, apply_ite] using h1
  refine ⟨b₁, b₂, u, Matrix.of A, hb₁, hs₁, hb₂, hs₂, ⟨hueig, hu1, fun j => ?_⟩, huHL,
    Matrix.isUnit_det_of_right_inverse hAB, hA⟩
  rw [hur]
  exact ⟨rfl, hf2 j⟩
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
