-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TilX.extGL_mem_ustd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:31:46.179767+00:00
-- url     : https://prove2.me/submissions/1067f98c-db5c-40f8-b64d-1e134915d206

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Theorems.hex_d2.hex_fc.Thm_GlobalTheory_Mem_Col2_TilX_cT_extM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
namespace GlobalTheory.Mem.Col2.TilX
theorem _root_.solution {hc : Formalism.BasicNotions.CMData F E} {y : GL (Fin n) (AfE F E)} (hy : y ∈ Formalism.L2.Herm.UstdAf hc n) :
    extGL hN y ∈ Formalism.L2.Herm.UstdAf hc N := by
  have e1 : ∀ m : ℕ, (1 : Matrix (Fin m) (Fin m) E).map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) = 1 := fun m =>
    Matrix.map_one _ (map_zero _) (map_one _)
  have h1 : cT (sigR hc.sig (FiniteAdeleRing (𝓞 F) F)) (y : Matrix (Fin n) (Fin n) (AfE F E)) *
      (1 : Matrix (Fin n) (Fin n) E).map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) * y =
      (1 : Matrix (Fin n) (Fin n) E).map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) := hy
  rw [e1, mul_one] at h1
  show cT (sigR hc.sig (FiniteAdeleRing (𝓞 F) F)) (extM hN y) *
      (1 : Matrix (Fin N) (Fin N) E).map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) * extM hN y =
      (1 : Matrix (Fin N) (Fin N) E).map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F))
  rw [e1, mul_one, cT_extM, ← extM_mul, h1, extM_one]
end GlobalTheory.Mem.Col2.TilX
