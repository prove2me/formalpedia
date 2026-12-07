-- Prove2me | solution 1 for P2M_GlobalTheory_DoubledPlaneEmb_map_mul___31e44c7cc516
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:04:04.550201+00:00
-- url     : https://prove2.me/submissions/534ea395-ad7a-4342-baba-b11def365ab2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero E] {σ : E →ₐ[F] E} {n n₁ : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin n₁) (Fin n₁) E} {ι : Matrix (Fin n) (Fin n₁) E} {x y : Fin n → E}
namespace GlobalTheory.DoubledPlaneEmb
theorem _root_.solution {a b c : Type} [Fintype b] (M : Matrix a b E) (N : Matrix b c E) :
    (M * N).map σ = M.map σ * N.map σ := Matrix.map_mul (f := (σ : E →+* E))
end GlobalTheory.DoubledPlaneEmb
