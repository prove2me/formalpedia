-- Prove2me | solution 1 for GlobalTheory.Cyc.Graded.toM_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:09:32.708431+00:00
-- url     : https://prove2.me/submissions/25c54301-fb90-4ebc-82c1-82cc276aea97

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_fd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOC
import Theorems.hex_1d.hex_36.Thm_GlobalTheory_Cyc_Graded_inclW_inj
import Theorems.hex_c7.hex_b4.Thm_GlobalTheory_Cyc_Graded_toM_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Graded
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.Cyc.Graded
theorem _root_.solution (i : ℤ) (g : GQ l) : ∃ lam : (Ainf l)ˣ, AI.actW g AI.ξ = lam * AI.ξ ∧
    ∀ a : Ainf l, actM (xiOK AI) i g (toM AI i a) =
      toM AI i (((lam ^ i : (Ainf l)ˣ) : Ainf l) * AI.actW g a) := by
  obtain ⟨u, ⟨b, hb⟩, ⟨b', hb'⟩, hu⟩ := (xiOK AI).2.2 g
  have hb1 : inclW l b = u := hb
  have hb2 : inclW l b' = ((u⁻¹ : (WCb l)ˣ) : WCb l) := hb'
  have hbb : b * b' = 1 := by
    apply inclW_inj
    rw [map_mul, hb1, hb2, map_one, Units.mul_inv]
  let lam : (Ainf l)ˣ := ⟨b, b', hbb, by rw [mul_comm, hbb]⟩
  have hmap : Units.map (inclW l).toMonoidHom lam = u := Units.ext hb1
  refine ⟨lam, ?_, fun a => ?_⟩
  · apply inclW_inj
    have h1 := inclW_act AI g AI.ξ
    have h2 : AI.actWCbHom g (inclW l AI.ξ) = u * inclW l AI.ξ := hu
    rw [map_mul]
    change inclW l (AI.actWHom g AI.ξ) = inclW l b * _
    rw [← h1, h2, hb1]
  · apply Subtype.ext
    change AI.actWCbHom g (((xiU AI ^ i : (WCb l)ˣ) : WCb l) * inclW l a) = _
    rw [toM_val, map_mul, act_zpow (act := AI.actWCbHom) g i u hu, inclW_act, map_mul, mul_zpow, Units.val_mul]
    have h3 : inclW l ((lam ^ i : (Ainf l)ˣ) : Ainf l) = ((u ^ i : (WCb l)ˣ) : WCb l) := by
      rw [← hmap, ← map_zpow]; rfl
    rw [h3]
    change _ = _ * (_ * inclW l (AI.actWHom g a))
    ring
end GlobalTheory.Cyc.Graded
