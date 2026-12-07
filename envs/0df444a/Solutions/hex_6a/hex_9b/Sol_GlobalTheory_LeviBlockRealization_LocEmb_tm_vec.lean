-- Prove2me | solution 1 for GlobalTheory.LeviBlockRealization.LocEmb.tm_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:34:28.48249+00:00
-- url     : https://prove2.me/submissions/84c088a1-9057-4421-8ce7-1dea9da35912

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixDiagonalColumnAction
import Theorems.hex_c5.hex_40.Thm_GlobalTheory_LeviBlockRealization_LocEmb_tm_inclR
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LeviBlockRealization GlobalTheory.LeviBlockRealization.LocEmb
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R R' : Type} [CommRing R] [Algebra F R] [CommRing R']
  [Algebra F R']
namespace GlobalTheory.LeviBlockRealization.LocEmb
theorem _root_.solution {n : ℕ} (φ : R →ₐ[F] R') (A : Matrix (Fin n) (Fin n) (R ⊗[F] E)) (z : Fin n → E)
    (h : A.map (tm E φ) *ᵥ (fun k => inclR (F := F) R' (z k)) = fun k => inclR (F := F) R' (z k)) (k : Fin n) :
    tm E φ ((A *ᵥ (fun k => inclR (F := F) R (z k))) k) = tm E φ (inclR (F := F) R (z k)) := by
  rw [RingHom.map_mulVec, tm_inclR]
  have e : (tm E φ) ∘ (fun k => inclR (F := F) R (z k)) = fun k => inclR (F := F) R' (z k) :=
    funext fun k => tm_inclR φ _
  rw [e, h]
end GlobalTheory.LeviBlockRealization.LocEmb
