-- Prove2me | solution 1 for GlobalTheory.TwU.LawAll.frm_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:33:42.026768+00:00
-- url     : https://prove2.me/submissions/ba7734af-2c1b-4b01-a1fa-e59106f5db4f

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_be.hex_c6.Thm_P2M_GlobalTheory_TwU_LawAll_ren__04bf2dcad53f
import Theorems.hex_a3.hex_6f.Thm_P2M_GlobalTheory_TwU_LawAll_split2__b5bf3add6332
import Theorems.hex_ec.hex_62.Thm_P2M_GlobalTheory_TwU_LawAll_comm2__9cc02a91bc51
import Theorems.hex_38.hex_be.Thm_GlobalTheory_TwU_LawAll_gl_move
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_c7.hex_a7.Thm_Formalism_L2_G_Pend_SA_mul
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {D : D7}
variable (X : Sys p) (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
  (fd : FData X D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (cS : ℂ_[p])
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)
namespace GlobalTheory.TwU.LawAll
theorem _root_.solution (hLP : LamPos X E pos lam ρ) (j : ℕ) (c : X.Lv.comp j) (L : (X.Pj j).Tup) (La' : X.Lt (j + 1))
    (γ : (X.Lv.lev j c).Γ) (e : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) D.host.E) (he : e * star e = 1)
    (hF : ∀ v, IsUnit (fd.frM j (c, L) v).det) (hG : ∀ v, IsUnit (fd.frM j (c, (X.Lv.lev j c).smul γ L) v).det)
    (hT : ∀ v, fd.frM j (c, (X.Lv.lev j c).smul γ L) v * (gamAt X j c γ v : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) =
      e.map (ρ v) * fd.frM j (c, L) v)
    (f : MvPowerSeries (D.what₂.Tau × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p]) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    SA X ℂ_[p] j (gamAt X j c γ) (resV (kapOf X pos j) (linSub (fun x y => cS * subBG E pos fd j (c, L) La' x y) f)) =
      resV (kapOf X pos j) (linSub (fun x y => cS * subBG E pos fd j (c, (X.Lv.lev j c).smul γ L) La' x y)
        (linSub (rMat cc δ lam e) f)) := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E
  rw [ren', ren', ren', split2' X E pos fd cS j (c, L) La' hF, split2' X E pos fd cS j (c, (X.Lv.lev j c).smul γ L) La' hG,
    SA_mul, gl_move X fd ρ j c L γ e he hF hG hT, ← SA_mul, comm2' X E pos fd cc δ lam cS ρ hLP j La' e he]
end GlobalTheory.TwU.LawAll
