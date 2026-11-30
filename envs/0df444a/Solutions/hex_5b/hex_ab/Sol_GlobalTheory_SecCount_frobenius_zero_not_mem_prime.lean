-- Prove2me | solution 1 for GlobalTheory.SecCount.frobenius_zero_not_mem_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:18:42.847068+00:00
-- url     : https://prove2.me/submissions/70974b79-0695-4109-ac89-4e8274ba5339

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_SecCount_frobenius_zero_not_mem_of_trdeg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ae.hex_55.Thm_GlobalTheory_FlagDim_fnFG_fnTrdeg_record


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SecCount
open MvPolynomial
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.SecCount
theorem _root_.solution (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j)
    (hG : GenFrEx (T.Q.Xo j) T.Q.c) (hT : GenFromTest (T.Q.Xo j) T.Q.c hG)
    (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO)) (N : ℕ) {wL : WeightFamilies.Wt D j}
    (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Z : Comp (T.Q.Xo j) T.Q.c)
    (𝔮 : Ideal ↥(Frac0 (recPlus h j hj) la w)) (h𝔮 : 𝔮.IsPrime) (hJ : Jid (recPlus h j hj) la w ≤ 𝔮)
    (hK : RingHom.ker (phiZ (recPlus h j hj) la N (Om Z) (formsEvR j hG hT Z) w) ≤ 𝔮) (k : ℕ)
    (F : (recPlus h j hj).Forms)
    (hF : emb (recPlus h j hj) la N F ∈ Vw (recPlus h j hj) la N (addL (wt0 D j) wL k))
    (hg : formsEvR j hG hT Z F ≠ 0) : CurveLoc.fr0 (recPlus h j hj) la N w k F hF ∉ 𝔮 :=
  frobenius_zero_not_mem_of_trdeg (recPlus h j hj) la N w (formsEvR j hG hT Z)
    ((GlobalTheory.FlagDim.fnFG_fnTrdeg_record D T.Q h.pins.2.2.2 j hj).2 Z).le 𝔮 h𝔮 hJ hK k F hF hg
end GlobalTheory.SecCount
