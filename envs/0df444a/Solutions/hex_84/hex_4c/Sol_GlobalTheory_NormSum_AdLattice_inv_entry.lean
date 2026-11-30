-- Prove2me | solution 1 for GlobalTheory.NormSum.AdLattice.inv_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:29:23.972218+00:00
-- url     : https://prove2.me/submissions/12ca5cc2-8350-4ff0-bff7-aa8f5f8fa509

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Theorems.hex_a0.hex_fd.Thm_GlobalTheory_NormSum_AdLattice_map_one_incl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.AdLattice
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.NormSum.AdLattice
theorem _root_.solution (σ : E →ₐ[F] E) (g : GL n 𝒜)
    (hg : g ∈ UPts σ (1 : Matrix n n E) (FiniteAdeleRing (𝓞 F) F)) (i j : n) :
    ((g⁻¹ : GL n 𝒜) : Matrix n n 𝒜) i j =
      sigR σ (FiniteAdeleRing (𝓞 F) F) ((g : Matrix n n 𝒜) j i) := by
  have hU : cT (sigR σ (FiniteAdeleRing (𝓞 F) F)) (g : Matrix n n 𝒜) * (1 : Matrix n n E).map ι *
      (g : Matrix n n 𝒜) = (1 : Matrix n n E).map ι := hg
  rw [map_one_incl, Matrix.mul_one] at hU
  have : ((g⁻¹ : GL n 𝒜) : Matrix n n 𝒜) = cT (sigR σ (FiniteAdeleRing (𝓞 F) F)) (g : Matrix n n 𝒜) :=
    Units.inv_eq_of_mul_eq_one_left hU
  rw [this]; rfl
end GlobalTheory.NormSum.AdLattice
