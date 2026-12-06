-- Prove2me | solution 1 for GlobalTheory.DnFv.exists_smul_mem_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:34:41.208989+00:00
-- url     : https://prove2.me/submissions/0e1a0928-35fc-4ea3-a4be-1bd5a9d4d6e0

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_76.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionModPrimeLevelPrimeSmulEq
import Definitions.hex_56.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MoveDownLevelFunctionalEq
import Theorems.hex_63.hex_57.Thm_GlobalTheory_CharVal_MaxV_mem_locP
import Theorems.hex_cc.hex_21.Thm_GlobalTheory_Mem_Col2_LvProj_localization_Lsh_eq_localization_N
import Theorems.hex_77.hex_05.Thm_GlobalTheory_TestLat_WeylLocal_le_locP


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
open GlobalTheory GlobalTheory.DnFv
open GlobalTheory.LvT.Pts GlobalTheory.Mem.Col2.LvProj
open Formalism.HermitianLatticesTheory (localization₂ dual)
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] {n : ℕ} {S : GStep E K n}
  {ST : Finset (HeightOneSpectrum (𝓞 E))} {A : TDat S ST} {T : ℕ}
omit [NumberField K] [StarRing K]
namespace GlobalTheory.DnFv
theorem _root_.solution {SG : Finset (HeightOneSpectrum (𝓞 E))} {d : Deco E n ST SG} (hd : d.Ok) {a : 𝓞 E} (ha : SepElt ST a) (P : ST)
    {y : Fin n → E} (hy : y ∈ d.Lsh) : ∃ s : 𝓞 E, s ∉ P.1.asIdeal ∧ s • y ∈ d.N := by
  have h := le_locP P.1 _ hy
  rw [localization_Lsh_eq_localization_N hd ha P rfl] at h
  exact (mem_locP _ _ _).1 h
end GlobalTheory.DnFv
