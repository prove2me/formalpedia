-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue.glue_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:26:12.752571+00:00
-- url     : https://prove2.me/submissions/ab1a2e8f-3db9-4860-b739-d338bf880ee8

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_6d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectorsStatement
import Definitions.hex_82.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameBorelChangeVectorsStatement
import Definitions.hex_3f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRingStatement
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSections
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_tanEquiv_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanEquiv_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
theorem _root_.solution (R : Type) [CommRing R] [IsReduced R]
    (Rel : ∀ (F : Type) [Field F], (R →+* F) → F → Prop)
    (huniq : ∀ (F : Type) [Field F] (ψ : R →+* F) (r r' : F), Rel F ψ r → Rel F ψ r' → r = r')
    (hcov : ∀ q : PrimeSpectrum R, ∃ g a : R, g ∉ q.asIdeal ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F), ψ g ≠ 0 → Rel F ψ (ψ a / ψ g)) :
    ∃ s : R, ∀ (F : Type) [Field F] (ψ : R →+* F), Rel F ψ (ψ s) := by
  classical

  let P : R → R → Prop := fun g a => ∀ (F : Type) [Field F] (ψ : R →+* F),
    (ψ g = 0 → ψ a = 0) ∧ (ψ g ≠ 0 → Rel F ψ (ψ a / ψ g))
  have hP : ∀ q : PrimeSpectrum R, ∃ g a : R, g ∉ q.asIdeal ∧ P g a := fun q => by
    obtain ⟨g, a, hg, h⟩ := hcov q
    refine ⟨g * g, a * g, fun hm => hg ((q.2.mem_or_mem hm).elim id id), fun F _ ψ => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · have : ψ g = 0 := by simpa [map_mul] using h0
      simp [this]
    · have h1 : ψ g ≠ 0 := fun h => h0 (by simp [h])
      have e : ψ (a * g) / ψ (g * g) = ψ a / ψ g := by
        rw [map_mul, map_mul]; field_simp
      rw [e]; exact h F ψ h1
  have hc : ∀ g a g' a', P g a → P g' a' → a * g' = a' * g := fun g a g' a' h h' => by
    have hz : a * g' - a' * g ∈ nilradical R := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro I hI
      haveI : I.IsPrime := hI
      let ψ : R →+* I.ResidueField := algebraMap R I.ResidueField
      have key : ψ (a * g' - a' * g) = 0 := by
        rw [map_sub, map_mul, map_mul]
        by_cases h1 : ψ g = 0
        · rw [(h _ ψ).1 h1, h1]; simp
        by_cases h2 : ψ g' = 0
        · rw [(h' _ ψ).1 h2, h2]; simp
        have := huniq _ ψ _ _ ((h _ ψ).2 h1) ((h' _ ψ).2 h2)
        field_simp at this
        linear_combination this
      have : a * g' - a' * g ∈ RingHom.ker ψ := key
      rwa [Ideal.ker_algebraMap_residueField] at this
    have : a * g' - a' * g = 0 := by
      rw [nilradical_eq_zero] at hz
      exact hz
    exact sub_eq_zero.1 this
  have htop : Ideal.span {g | ∃ a, P g a} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, a, hg, h⟩ := hP ⟨m, hm.isPrime⟩
    exact hg (hle (Ideal.subset_span ⟨a, h⟩))
  have h1 : (1 : R) ∈ Ideal.span {g | ∃ a, P g a} := by rw [htop]; trivial

  have gen : ∀ x ∈ Ideal.span {g | ∃ a, P g a}, ∃ s : R, ∀ g a, P g a → s * g = x * a := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g' hg' =>
      obtain ⟨a', h'⟩ := hg'
      exact ⟨a', fun g a h => by
        have := hc g a g' a' h h'
        linear_combination -this⟩
    | zero => exact ⟨0, fun _ _ _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨s + t, fun g a h => by rw [add_mul, add_mul, hs g a h, ht g a h]⟩
    | smul r x _ hx =>
      obtain ⟨s, hs⟩ := hx
      exact ⟨r * s, fun g a h => by
        rw [smul_eq_mul, mul_assoc, hs g a h, mul_assoc]⟩
  obtain ⟨s, hs⟩ := gen 1 h1
  refine ⟨s, fun F _ ψ => ?_⟩
  let q : PrimeSpectrum R := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
  obtain ⟨g, a, hg, h⟩ := hP q
  have hg' : ψ g ≠ 0 := hg
  have e : ψ s = ψ a / ψ g := by
    have := congrArg ψ (hs g a h)
    rw [map_mul, map_mul, map_one, _root_.one_mul] at this
    rw [← this]; field_simp
  rw [e]
  exact (h F ψ).2 hg'
end GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
