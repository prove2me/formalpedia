-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LMuId.transfer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:08.489747+00:00
-- url     : https://prove2.me/submissions/fc7c60b8-e45e-421b-86de-c2f0afbef28a

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_83.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfiniteStatement
import Definitions.hex_d1.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_FromColsSmulApply
import Theorems.hex_1d.hex_be.Thm_PositivityTheory_Rg_Rsw_L_LMuId_continuous_jn
import Theorems.hex_50.hex_dd.Thm_PositivityTheory_Rg_Rsw_L_LMuId_continuous_yv
import Theorems.hex_28.hex_a4.Thm_PositivityTheory_Rg_Rsw_L_LMuId_good_neg
import Theorems.hex_e4.hex_d1.Thm_PositivityTheory_Rg_Rsw_L_LMuId_good_pos
import Theorems.hex_7b.hex_29.Thm_PositivityTheory_Rg_Rsw_L_LMuId_intOff_jn
import Theorems.hex_e7.hex_65.Thm_PositivityTheory_Rg_Rsw_L_LMuId_jn_smul
import Theorems.hex_a9.hex_45.Thm_PositivityTheory_Rg_Rsw_L_LMuId_measurable_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LMuId
variable {D : D7} {a b r t n : ℕ}
theorem solution (hn : r + t = n) {V : HSp D} {b₀ : HermE D r} {S : Finset (Pl D)} {e : AE D}
    (ν : Measure (Mx D V.rank r × Mx D V.rank t))
    (hyv : ∀ z : Mx D V.rank r × Mx D V.rank t, IntOff S z.1 → IntOff S z.2 →
      IntOff S (yv V b₀ z) ∧ yv V b₀ (e • z.1, e • z.2) = e • yv V b₀ z)
    (Φ : Mx D V.rank n → ℂ) (η : Mx D r t → ℂ) (hΦc : Continuous Φ) (hηc : Continuous η) (hΦ : Good S e Φ)
    (hη : Good S e η) :
    ∫ z, Φ (jn hn z.1 z.2) * conj (η (yv V b₀ z)) ∂((ν.restrict {z | IntOff S z.1 ∧ IntOff S z.2}).map
      fun z => (e • z.1, e • z.2)) = ∫ z, Φ (jn hn z.1 z.2) * conj (η (yv V b₀ z)) ∂ν := by
  set F : Mx D V.rank r × Mx D V.rank t → ℂ := fun z => Φ (jn hn z.1 z.2) * conj (η (yv V b₀ z)) with hF
  set s : Set (Mx D V.rank r × Mx D V.rank t) := {z | IntOff S z.1 ∧ IntOff S z.2} with hs
  have hFc : Continuous F := (hΦc.comp (continuous_jn hn)).mul (Complex.continuous_conj.comp (hηc.comp (continuous_yv V b₀)))
  have hfc : Continuous fun z : Mx D V.rank r × Mx D V.rank t => (e • z.1, e • z.2) :=
    ((continuous_const_smul e).comp continuous_fst).prodMk ((continuous_const_smul e).comp continuous_snd)
  have key : ∀ z ∈ s, F (e • z.1, e • z.2) = F z := by
    rintro z ⟨h1, h2⟩
    obtain ⟨hy, hye⟩ := hyv z h1 h2
    have hj : IntOff S (jn hn z.1 z.2) := (intOff_jn S hn z.1 z.2).2 ⟨h1, h2⟩
    simp only [hF, hye, jn_smul]
    rw [← good_pos hΦ hj, ← good_pos hη hy]
  have off : ∀ z ∉ s, F z = 0 := by
    intro z hz
    have hj : ¬ IntOff S (jn hn z.1 z.2) := fun h => hz ((intOff_jn S hn z.1 z.2).1 h)
    simp only [hF, good_neg hΦ hj, zero_mul]
  rw [integral_map (measurable_sm e).aemeasurable hFc.aestronglyMeasurable]
  have hae : ∀ᵐ z ∂(ν.restrict s), F (e • z.1, e • z.2) = F z := by
    have hm : MeasurableSet {a : Mx D V.rank r × Mx D V.rank t | ¬F (e • a.1, e • a.2) = F a} :=
      (isOpen_ne_fun (hFc.comp hfc) hFc).measurableSet
    rw [ae_iff, Measure.restrict_apply hm]
    convert measure_empty (μ := ν)
    exact Set.eq_empty_iff_forall_notMem.2 fun z hz => hz.1 (key z hz.2)
  rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero off]
