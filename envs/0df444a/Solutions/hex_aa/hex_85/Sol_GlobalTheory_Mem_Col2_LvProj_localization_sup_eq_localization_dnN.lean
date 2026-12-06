-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LvProj.localization_sup_eq_localization_dnN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:36:12.841318+00:00
-- url     : https://prove2.me/submissions/29ebc99b-37ca-4e22-ba86-a14942fea961

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_76.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionModPrimeLevelPrimeSmulEq
import Theorems.hex_04.hex_43.Thm_GlobalTheory_Mem_Col2_LvProj_localization_L_eq_localization_dnN
import Theorems.hex_bc.hex_da.Thm_GlobalTheory_Mem_Col2_LvProj_sup_le_locP
import Theorems.hex_e4.hex_65.Thm_Formalism_L2_Col_localization_le_of_le_localization
import Theorems.hex_5a.hex_e8.Thm_GlobalTheory_TransLoc_localization_le_of_smul_mem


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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LvProj
open GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂ dual)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {d : Deco E n ST SG} {a : 𝓞 E}
namespace GlobalTheory.Mem.Col2.LvProj
theorem _root_.solution (hd : d.Ok) (ha : SepElt ST a) (P : ST) (hne : conjPrime₂ P.1 ≠ P.1) {A : Submodule (𝓞 E) (Fin n → E)}
    (hA : A = d.L ⊔ P.1.asIdeal • d.Lsh) : localization₂ P.1.asIdeal A = localization₂ P.1.asIdeal (d.dnN P) := by
  subst hA
  rw [← localization_L_eq_localization_dnN hd P hne]
  exact le_antisymm (localization_le_of_le_localization _ (sup_le_locP hd ha P))
    (localization_le_of_smul_mem (one_notMem P.1) fun x hx => by rw [one_smul]; exact Submodule.mem_sup_left hx)
end GlobalTheory.Mem.Col2.LvProj
