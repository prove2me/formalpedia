-- Prove2me | solution 1 for CVQKD.Channels.finiteSourceOutput_conditional
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:46.09425+00:00
-- url     : https://prove2.me/submissions/b1cb4c33-52d8-4b61-bc28-17913314a948

import Definitions.hex_be.hex_03.Def_CVQKD_Channels_Algebra
import Definitions.hex_7a.hex_ff.Def_CVQKD_Channels_ConditionalSource
import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_85.hex_ed.Def_CVQKD_Channels_SourceApproximation
import Definitions.hex_95.hex_c1.Def_CVQKD_Channels_SourceSeries
import Definitions.hex_73.hex_32.Def_CVQKD_Channels_SourceState
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Theorems.hex_4e.hex_c2.Thm_CVQKD_Channels_rankOneTC_smul

noncomputable section

section
/-! Exact conditional mixed source identity. Limits of channel inputs use the
genuine Hermitian trace norm and its proved continuous channel action. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem sourceBra_single (n : ℕ) [DecidableEq (Occupation (Fin n))]
    (x : Space (Fin n)) (d : Occupation (Fin n)) (v : G) :
    eveBra x (lp.single (E := fun _ : Occupation (Fin n) => G) 2 d v) = conj (x d) • v := by
  have he : lp.single (E := fun _ : Occupation (Fin n) => G) 2 d v =
      eveProduct (occupationKet d) v := by
    apply lp.ext
    funext a
    simp only [eveProduct_apply, occupationKet_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [he, eveBra_product, ← inner_conj_symm (𝕜 := ℂ) x (occupationKet d), occupationKet_inner_vector]

private theorem conditionalCutoff_eq_sum (n : ℕ) (p : Parameter) (L : ℕ) (x : Space (Fin n)) :
    conditionalCutoff n p L x = ∑ d ∈ cutoffSet (Fin n) L,
      (sourceCoeff n p d * conj (x d)) • occupationKet d := by
  simp only [conditionalCutoff, evePhotonCutoff_eq_sum, map_sum, sourceBra_single,
    source_apply, smul_smul]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_comm]

private theorem sourceEntry_conditional (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Space (Fin n)) (i j : Occupation (Fin n)) :
    crossMap (eveBra x) (eveBra x) (sourceEntry n p N i j) =
      N.map (rankOneTC ((sourceCoeff n p i * conj (x i)) • occupationKet i)
        ((sourceCoeff n p j * conj (x j)) • occupationKet j)) := by
  have hbra (a : Occupation (Fin n)) : inner ℂ x (occupationKet a) = conj (x a) := by
    rw [← inner_conj_symm (𝕜 := ℂ) x (occupationKet a), occupationKet_inner_vector]
  rw [sourceEntry, map_smul, crossMap_comp, eveBraKet, eveBraKet, rankOneTC_smul, map_smul]
  apply Subtype.ext
  ext v
  simp only [crossMap_val, Submodule.coe_smul, smul_apply, comp_apply,
    map_smulₛₗ, adjoint_one, one_apply_eq_self,
    hbra, map_mul, starRingEnd_apply, smul_smul]
  match_scalars
  change sourceCoeff n p i * conj (sourceCoeff n p j) * (conj (conj (x j)) * conj (x i)) * 1 =
    sourceCoeff n p i * conj (x i) * (conj (sourceCoeff n p j) * conj (conj (x j))) * 1
  ring
end CVQKD.Channels
end

/-! Exact conditional mixed source identity. Limits of channel inputs use the
genuine Hermitian trace norm and its proved continuous channel action. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
open CVQKD
open CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) (x : Space (Fin n)) :
    crossMap (eveBra x) (eveBra x) (finiteSourceOutput n p N L) =
      N.map (rankOneTC (conditionalCutoff n p L x) (conditionalCutoff n p L x)) := by
  rw [finiteSourceOutput_eq_sum, conditionalCutoff_eq_sum, rankOneTC_sum]
  simp only [map_sum, sourceEntry_conditional]
