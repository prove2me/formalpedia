-- Prove2me | solution 1 for GlobalTheory.AdTh.LatOf.finTens_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:07:37.314153+00:00
-- url     : https://prove2.me/submissions/034d6f76-3f7d-4651-aaf3-e08c6e8423a8

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Theorems.hex_d7.hex_a8.Thm_GlobalTheory_LatVac_char_rat
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_03.hex_e4.Thm_GlobalTheory_LatVac_finTens_mem_latO
import Theorems.hex_69.hex_47.Thm_GlobalTheory_LatVac_one_mem_intAf
import Theorems.hex_37.hex_8f.Thm_GlobalTheory_LatVac_symplO_finTens
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_T_exists_dual_family_selfDual_hermitianSpace
import Theorems.hex_50.hex_5a.Thm_GlobalTheory_T_rationalHermitianRankOneLattice_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.LatOf
open GlobalTheory.LatVac
variable {D : D7}
namespace GlobalTheory.AdTh.LatOf
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S T : HSp D}
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (M : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    finTens 1 M ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True) ↔
      M ∈ latRat S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) := by
  refine ⟨fun h => ?_, finTens_mem_latO (one_mem_intAf _)⟩
  refine (GlobalTheory.T.rationalHermitianRankOneLattice_selfDual D S T ΛS ΛT hS hT (GlobalTheory.T.exists_dual_family_selfDual_hermitianSpace D S ΛS hS) _).2 fun ℓ hℓ => ?_
  have h1 := char_sympl_eq_one hψ hS hT h (finTens_mem_latO (one_mem_intAf _) hℓ)
  rw [symplO_finTens, one_mul, one_mul] at h1
  exact (char_rat hψ _).1 h1
end GlobalTheory.AdTh.LatOf
