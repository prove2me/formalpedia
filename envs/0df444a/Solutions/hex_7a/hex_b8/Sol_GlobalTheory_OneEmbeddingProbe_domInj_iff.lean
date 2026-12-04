-- Prove2me | solution 1 for GlobalTheory.OneEmbeddingProbe.domInj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:52.894863+00:00
-- url     : https://prove2.me/submissions/95ea3492-db8b-49a2-b371-29b6d6648ece

import Mathlib
import Definitions.hex_59.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreExists
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_a2.hex_42.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_MemSSgtOfZeroOnDom
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReadingLinearIndependentAndInjective
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
import Theorems.hex_9b.hex_1a.Thm_GlobalTheory_OneEmbeddingProbe_rdU_eq_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneEmbeddingProbe
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.OneEmbeddingProbe
theorem _root_.solution (U : Unf Xo c σ r) : RdDomInj1 U ↔
    ∀ a n, Dom a n → ∀ f ∈ sec Xo c a n, rdU U f = 0 → f = 0 :=
  ⟨fun h a n hd f hf h0 => h a n hd f hf (h0 ▸ Submodule.zero_mem _) (fun k x _ => by rw [h0]; rfl),
   fun h a n hd f hf _ h0 => h a n hd f hf (rdU_eq_zero U f h0)⟩
end GlobalTheory.OneEmbeddingProbe
