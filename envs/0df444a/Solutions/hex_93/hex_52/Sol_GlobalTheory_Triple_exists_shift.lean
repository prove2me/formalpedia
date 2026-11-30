-- Prove2me | solution 1 for GlobalTheory.Triple.exists_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:57:13.264702+00:00
-- url     : https://prove2.me/submissions/384dea64-68f5-42ec-be7c-0d564ac107ed

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TameGeneratorProjectors
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_GalChar_exists_isGal
import Theorems.hex_08.hex_94.Thm_GlobalTheory_HeckeGal_isAlgPos_of_isAlg
import Theorems.hex_0c.hex_c0.Thm_GlobalTheory_Mem_CharAlg_isAlg_even_odd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.L2.Host (HChar CharFrame embLL0 eExp ValLL0)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ block)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE toFb)
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary (embOver)
variable {D : D7}
variable (C : CharFrame D)
variable {C} {X : NTw D.R D.host D.what₂ D.LL0 D.nd} {i : X.Tw} {b : Bool} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om}
namespace GlobalTheory.Triple
theorem _root_.solution (ha : IsGlobalArtin art) (hC : ValLL0 D C) (ρ : Reading X i b) :
    ∃ (ν : GalE D →* (X.O0 i)ˣ) (n : _), IsGal art ρ.κ ρ.ι (shiftChar C) n ν := by
  obtain ⟨n, hn⟩ := (GlobalTheory.Mem.CharAlg.isAlg_even_odd D.R D.host).2 C.eta C.isEta.inf D.R.t D.R.t_odd
  have h1 : GlobalTheory.HeckeGal.IsAlgPos (shiftChar C) n := by
    rw [shiftChar, block, one_mul]
    exact GlobalTheory.HeckeGal.isAlgPos_of_isAlg hn
  obtain ⟨ν, hν⟩ := GlobalTheory.GalChar.exists_isGal (X.twistBaseCoefficientRing_isAdic i) ρ.κ_alg ha h1 ρ.read
    (GlobalTheory.GalChar.AlmostIn.block (μ := 1) (Filter.Eventually.of_forall fun v => ⟨1, map_one _⟩) hC.eta D.R.t_odd)
  exact ⟨ν, n, hν⟩
end GlobalTheory.Triple
