-- Prove2me | solution 1 for GlobalTheory.Published.FlathFactorisation.isIsotypic_of_uEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:02:37.206538+00:00
-- url     : https://prove2.me/submissions/99f17414-14c4-4f40-9989-7885fd29b088

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_42.hex_b0.Thm_GlobalTheory_AutMult_isoPart_le
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.AutMult
open Formalism.MainNotions.KudlaSiegelWeil (Restr)
open Formalism.MainNotions.SchurIrreducible (Pl)
open GlobalTheory.PRep (IsAdmissible fixed)
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.Published
open GlobalTheory.Published.FlathFactorisation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {π : GAd σ J →* (H →L[ℂ] H)} {π' : GAd σ J →* (H' →L[ℂ] H')}
namespace GlobalTheory.Published.FlathFactorisation
theorem _root_.solution {G X : Type} [Group G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {ρ' : G →* (H' →L[ℂ] H')} (e : UEquiv ρ ρ') (h : IsIsotypic δ ρ) :
    IsIsotypic δ ρ' := by
  obtain ⟨e, he⟩ := e
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  have : isoPart δ ρ ⊤ ≤ (isoPart δ ρ' ⊤).comap (e.toLinearEquiv : H →ₗ[ℂ] H') :=
    isoPart_le ((Submodule.isClosed_topologicalClosure _).preimage e.continuous) fun T hT x =>
      apply_mem_isoPart (T := (e : H →L[ℂ] H') ∘L T)
        (mem_homIn_top.2 fun g x => (congrArg e (hT.2 g x)).trans (he g _)) x
  exact this (h.ge Submodule.mem_top)
end GlobalTheory.Published.FlathFactorisation
