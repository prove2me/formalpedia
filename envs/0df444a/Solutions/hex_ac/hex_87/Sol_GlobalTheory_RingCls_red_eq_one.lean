-- Prove2me | solution 1 for GlobalTheory.RingCls.red_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:50:10.645127+00:00
-- url     : https://prove2.me/submissions/5e77289b-ad72-4057-93b9-8b02958de406

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
variable {E : Type} [Field E] [NumberField E]
variable {B : Type} [CommGroup B]
namespace GlobalTheory.RingCls
theorem _root_.solution {v : HeightOneSpectrum (𝓞 E)} {a : unitIdl E} (h : red v a = 1) :
    Valued.v (((a : Ideles E) : AdeleRing (𝓞 E) E).2 v - 1) < 1 := by
  have h1 : IsLocalRing.residue (v.adicCompletionIntegers E)
      (⟨((a : Ideles E) : AdeleRing (𝓞 E) E).2 v, (a.2 v).le⟩ - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]; exact h
  rw [IsLocalRing.residue_eq_zero_iff] at h1
  exact (Valuation.mem_maximalIdeal_iff _ _).1 h1
end GlobalTheory.RingCls
