-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.InertiaSplit.toEndC_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:24.880702+00:00
-- url     : https://prove2.me/submissions/a5203e8b-d431-4dfb-b129-d7d5b379b07f

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_60.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqAlgebraMapOfCharpoly
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.InertiaSplit
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.WeilDeligne.InertiaSplit
theorem _root_.solution (ι : Qbar l ≃+* ℂ) {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (Qbar l)) (v : n → Qbar l) :
    toEndC ι M (fun k => ι (v k)) = fun i => ι ((M.mulVec v) i) := by
  funext i
  rw [toEndC_apply, Matrix.toLin'_apply]
  exact (RingHom.map_mulVec ι.toRingHom M v i).symm
end GlobalTheory.WeilDeligne.InertiaSplit
