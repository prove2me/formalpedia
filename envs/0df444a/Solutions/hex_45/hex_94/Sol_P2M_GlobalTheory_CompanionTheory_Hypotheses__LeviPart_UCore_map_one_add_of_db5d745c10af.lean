-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_map_one_add_of_db5d745c10af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:45:01.77492+00:00
-- url     : https://prove2.me/submissions/99bf4b0b-7d6e-4c48-a592-a77e58c2f89c

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_7c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDecompositionUnipotentLevi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_3f.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_6f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryElementPrescribedBlocks
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {n a b : ℕ}
    (P : Matrix (Fin n) (Fin a) A) (Q : Matrix (Fin a) (Fin n) A) (R : Matrix (Fin n) (Fin b) A) (S : Matrix (Fin b) (Fin n) A)
    {p : Matrix (Fin n) (Fin a) B} {q : Matrix (Fin a) (Fin n) B} {r : Matrix (Fin n) (Fin b) B} {s : Matrix (Fin b) (Fin n) B}
    (hp : P.map φ = p) (hq : Q.map φ = q) (hr : R.map φ = r) (hs : S.map φ = s) :
    (1 + P * Q + R * S).map φ = 1 + p * q + r * s := by
  subst hp hq hr hs
  rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_mul, Matrix.map_mul]
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore
