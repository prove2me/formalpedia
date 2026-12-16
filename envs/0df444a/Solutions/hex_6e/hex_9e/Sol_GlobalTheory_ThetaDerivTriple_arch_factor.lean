-- Prove2me | solution 1 for GlobalTheory.ThetaDerivTriple.arch_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:51:37.517591+00:00
-- url     : https://prove2.me/submissions/3ad8107a-7b0d-4084-bbcb-13c8691b3295

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_00.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleRealWeilIdentity
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInfinitePlaceApprox
import Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeSchwartz
import Definitions.hex_23.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineW
import Theorems.hex_bc.hex_ec.Thm_GlobalTheory_ThetaDerivTriple_comm_heisA
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_ef.hex_13.Thm_GlobalTheory_ArchFactorFin_comm_heisA
import Theorems.hex_6f.hex_ff.Thm_GlobalTheory_ArchFactorFin_exists_arch_factor_of_comm
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK
open Filter Topology Metric
noncomputable section
open scoped Classical Matrix
open GlobalTheory GlobalTheory.ThetaDerivTriple
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThetaDerivTriple
theorem _root_.solution {σ : E →ₐ[F] E} {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
    {om' : Rep σ G.V' G.W} (hT : IsTriple B G X om om') {h : UA σ G.W.J} (hh : h ∈ UAt σ G.W (evI F))
    (f : SInf F (Fin a' × Fin (a + a'))) : ∃ u : SInf F (Fin a' × Fin (a + a')),
      ∀ g ∈ SB (Fin a' × Fin (a + a') → Af F), om' (1, h) (pureA F f g) = pureA F u g :=
  GlobalTheory.ArchFactorFin.exists_arch_factor_of_comm B.ψ hT.base.std (om' (1, h))
    (fun Φ hΦ => hT.weil'.1.1.toIsSplitting.pres h Φ hΦ) (fun x y Φ hΦ => comm_heisA hT hh x y hΦ) f
end GlobalTheory.ThetaDerivTriple
