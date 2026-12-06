-- Prove2me | solution 1 for GlobalTheory.LevelProduct.levProd_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:45:23.329612+00:00
-- url     : https://prove2.me/submissions/39066703-ce2a-423f-a516-a61a2a085e01

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Theorems.hex_22.hex_79.Thm_GlobalTheory_LevelProduct_cmp_supp
import Theorems.hex_db.hex_31.Thm_GlobalTheory_LevelProduct_cmp_triv
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_LevelProduct_cmp_mem_of_mem
import Theorems.hex_fc.hex_ce.Thm_GlobalTheory_LevelProduct_mem_of_cmp_mem
import Theorems.hex_6e.hex_15.Thm_GlobalTheory_LevelProduct_finite_cmp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f0.hex_8d.Thm_GlobalTheory_IdemSupport_placeIdem_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
open GlobalTheory GlobalTheory.LevelProduct
namespace GlobalTheory.LevelProduct
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type)
    [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → ∀ i, LevProd R i := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F _ _ i
  have hH : (R.datWp i R.triv).P.H = ⊥ := rfl
  refine ⟨fun k hk => hk.1, fun k _ => ?_, fun v => cmp (Wc D i) v, fun v f hf g => ?_, fun g hg =>
    ⟨⟨fun h v => cmp_mem_of_mem hH h v, mem_of_cmp_mem hH hg⟩, finite_cmp g⟩⟩
  · unfold levChi levFn
    have h1 : ∀ x, ext1 (R.datWp i R.triv).P.H (R.datWp i R.triv).P.chi x = 1 := by
      intro x
      unfold ext1
      split_ifs <;> rfl
    rw [h1, one_mul, Finset.prod_eq_one, Finset.prod_eq_one, one_mul, Units.val_one]
    · intro PP hP
      exact absurd hP (Finset.notMem_empty _)
    · intro PP _
      exact Finset.prod_eq_one fun c hc => absurd hc (Finset.notMem_empty _)
  · obtain ⟨ε, hε, rfl⟩ := hf
    obtain rfl := placeIdem_unique hε (epsF_spec v)
    exact ⟨cmp_supp _ v g, cmp_triv _ v g⟩
end GlobalTheory.LevelProduct
