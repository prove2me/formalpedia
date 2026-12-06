-- Prove2me | solution 2 for GlobalTheory.DownLift.GenSplit.relOff_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:47:13.254059+00:00
-- url     : https://prove2.me/submissions/524b4304-4cad-41f9-b95b-29168c529014

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointEigenvectorsEqZeroOfSumEqZero
import Definitions.hex_7e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRelationsExtendToPlaceCommonEigen
import Theorems.hex_2c.hex_40.Thm_GlobalTheory_DownLift_GenSplit_heisO_injective
import Theorems.hex_4d.hex_c9.Thm_GlobalTheory_DownLift_GenSplit_heisO_fun_zero
import Theorems.hex_7e.hex_3e.Thm_GlobalTheory_DownLift_GenSplit_comb_sum_single
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_31.hex_f6.Thm_GlobalTheory_SplitScalar_heisO_sum
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenSplit
variable {D : D7}
namespace GlobalTheory.DownLift.GenSplit
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {Sb : Finset (FinPl D)} {p f : WO S T → ℂ}
    (hR : RelOff ψ S T Sb p f) (w : WO S T) (s : Finset (WO S T)) (a e : WO S T → ℂ) (r : WO S T → WO S T)
    (hr : ∀ u ∈ s, OffPl Sb (r u))
    (hp : ∀ u ∈ s, heisO ψ S T u p = e u • heisO ψ S T w (heisO ψ S T (r u) p))
    (hf : ∀ u ∈ s, heisO ψ S T u f = e u • heisO ψ S T w (heisO ψ S T (r u) f))
    (h0 : ∑ u ∈ s, a u • heisO ψ S T u p = 0) : ∑ u ∈ s, a u • heisO ψ S T u f = 0 := by
  classical
  set c' : WO S T →₀ ℂ := ∑ u ∈ s, Finsupp.single (r u) (a u * e u) with hc'
  have key : ∀ X : WO S T → ℂ, (∀ u ∈ s, heisO ψ S T u X = e u • heisO ψ S T w (heisO ψ S T (r u) X)) →
      ∑ u ∈ s, a u • heisO ψ S T u X = heisO ψ S T w (comb ψ S T c' X) := by
    intro X hX
    rw [hc', comb_sum_single, GlobalTheory.SplitScalar.heisO_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hX u hu, GlobalTheory.SplitScalar.heisO_smul, smul_smul]
  have hsupp : ∀ u ∈ c'.support, OffPl Sb u := by
    intro u hu
    obtain ⟨x, hx, hx'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hu)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx')]
    exact hr x hx
  have hp0 : comb ψ S T c' p = 0 := by
    apply heisO_injective ψ S T w
    rw [← key p hp, h0, heisO_fun_zero]
  rw [key f hf, hR c' hsupp hp0, heisO_fun_zero]
end GlobalTheory.DownLift.GenSplit
