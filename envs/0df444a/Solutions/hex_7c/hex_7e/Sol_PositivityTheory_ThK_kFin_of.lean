-- Prove2me | solution 1 for PositivityTheory.ThK.kFin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:45:30.597477+00:00
-- url     : https://prove2.me/submissions/ec9bd880-6ad2-4c60-a80c-132845402099

import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_25.hex_1b.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_FinSplit
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
namespace PositivityTheory.ThK
theorem _root_.solution (h1 : FinRam) (h2 : FinSplit) (h3 : FinInert) : GlobalTheory.ThK.KFin := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT
  have h : ∀ v, ∃ R, IsFinAt B G X om om' R v := fun v => by
    by_cases hv : v ∈ X.T
    · exact h1 F E σ B a a' G X om om' hT v hv
    · rcases isEmpty_or_nonempty (E →ₐ[F] Fv F v) with he | he
      · exact h3 F E σ B a a' G X om om' hT v ⟨hv, he⟩
      · exact h2 F E σ B a a' G X om om' hT v ⟨hv, he⟩
  choose R hR using h
  exact ⟨{ Pi := fun v => (R v).Pi v, p := fun v => (R v).p v, p' := fun v => (R v).p' v },
    fun v => (hR v).onto, fun v => (hR v).onto', fun v => (hR v).inv, fun v => (hR v).inv', fun v => (hR v).equiv,
    fun v => (hR v).nontriv, fun v => (hR v).irred, fun v => (hR v).sph, fun v hv => (hR v.1).zeta v.2 hv⟩
end PositivityTheory.ThK
