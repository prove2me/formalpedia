-- Prove2me | solution 1 for GlobalTheory.FlagMod.LowRank.genIn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:18.277482+00:00
-- url     : https://prove2.me/submissions/62a8ba4f-2c9e-4bab-b618-4ce2696b527d

import Mathlib
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_36.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRingHomOfIsLieComb
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankEqOfExistsUniqueComb
import Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEigenProjectorRingOfIntegers
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsOpenImmersionOfSurj
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelField
import Theorems.hex_a6.hex_5d.Thm_GlobalTheory_FlagMod_LowRank_exists_field
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_77.hex_ed.Thm_GlobalTheory_FlagMod_ev_congr
import Theorems.hex_45.hex_72.Thm_GlobalTheory_FlagMod_ev_spMap_tau
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.FlagMod.LowRank
theorem _root_.solution {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
    (h : ∀ (M : MChart Y) (L : Type) [Field L] (f : Γ(Y.X, M.U) →+* L), Function.Injective f →
      ∃ (_ : Algebra c.F L) (y : Sp L ⟶ Xo.XF c),
      y ≫ pullback.snd _ _ = spMap (algebraMap c.F L) ∧ y ≫ Y.j = spMap f ≫ tau M.hU) :
    GenIn Y := fun M => by
  have := M.dom
  obtain ⟨L, _, f, hf⟩ := exists_field Γ(Y.X, M.U)
  obtain ⟨A, y, h1, h2⟩ := h M L f hf
  have hU : ⊤ ≤ (y ≫ Y.j) ⁻¹ᵁ M.U := h2 ▸ le_preimage_comp _ (tau_le M.hU le_rfl)
  refine ⟨L, inferInstance, A, y, hU, h1, ?_⟩
  rw [ev_congr h2 _ _ (h2 ▸ hU), ev_spMap_tau]
  exact hf
end GlobalTheory.FlagMod.LowRank
