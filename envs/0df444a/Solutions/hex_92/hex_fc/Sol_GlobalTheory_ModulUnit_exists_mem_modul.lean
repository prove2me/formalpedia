-- Prove2me | solution 1 for GlobalTheory.ModulUnit.exists_mem_modul
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:55:51.008994+00:00
-- url     : https://prove2.me/submissions/1a9a6114-ea87-4679-b1cf-86157c21abef

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionLocallyPrincipal
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_78.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TmulOneMemIntAt
import Definitions.hex_72.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlace
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodIdealZpowCompletionAdeleConjIff
import Definitions.hex_6f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionalIdealCompletionMulModulusOffExceptiona
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.ChiGrid
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Pointwise
open GlobalTheory GlobalTheory.ModulUnit
variable {D : D7}
variable {T : Type} {L : LevCh D T}

namespace P2M_92fcd123

theorem key {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra.IsIntegral A B]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum A)) (w : IsDedekindDomain.HeightOneSpectrum A → IsDedekindDomain.HeightOneSpectrum B)
    (d : IsDedekindDomain.HeightOneSpectrum A → ℕ) (hw : ∀ v ∈ S, (w v).under A = v) (v : IsDedekindDomain.HeightOneSpectrum A)
    (hv : v ∉ S) :
    ∃ s : A, s ∉ v.asIdeal ∧ algebraMap A B s ∈ ∏ v' ∈ S, (w v').asIdeal ^ d v' := by
  classical
  have hI : ¬ (∏ v' ∈ S, v'.asIdeal ^ d v') ≤ v.asIdeal := by
    intro h
    obtain ⟨v', hv', hle⟩ := (Ideal.IsPrime.prod_le v.isPrime).mp h
    have hle' : v'.asIdeal ≤ v.asIdeal := Ideal.IsPrime.le_of_pow_le hle
    have heq : v'.asIdeal = v.asIdeal :=
      (IsDedekindDomain.HeightOneSpectrum.isMaximal v').eq_of_le v.isPrime.ne_top hle'
    have : v' = v := IsDedekindDomain.HeightOneSpectrum.ext heq
    exact hv (this ▸ hv')
  obtain ⟨s, hsI, hsv⟩ := Set.not_subset.mp hI
  refine ⟨s, hsv, ?_⟩
  have hmap : Ideal.map (algebraMap A B) (∏ v' ∈ S, v'.asIdeal ^ d v') ≤
      ∏ v' ∈ S, (w v').asIdeal ^ d v' := by
    have hmp : Ideal.map (algebraMap A B) (∏ v' ∈ S, v'.asIdeal ^ d v') =
        ∏ v' ∈ S, Ideal.map (algebraMap A B) (v'.asIdeal ^ d v') :=
      _root_.map_prod (Ideal.mapHom (algebraMap A B)) _ _
    rw [hmp]
    apply Finset.prod_le_prod'
    intro v' hv'
    rw [Ideal.map_pow]
    apply Ideal.pow_right_mono
    rw [Ideal.map_le_iff_le_comap]
    have h1 := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (hw v' hv')
    rw [IsDedekindDomain.HeightOneSpectrum.under_asIdeal] at h1
    first
    | exact h1.symm.le
    | exact h1 ▸ le_refl _
    | (rw [← h1]; rfl)
  exact hmap (Ideal.mem_map_of_mem _ hsI)

end P2M_92fcd123

theorem solution (P : Places L) (sc : Consts) {v : GlobalTheory.FinPl.Pl D} (hv : v ∉ P.S0) :
    ∃ s : 𝓞 D.host.F, s ∉ v.asIdeal ∧ algebraMap (𝓞 D.host.F) (𝓞 D.host.E) s ∈ P.modul sc := by
  exact P2M_92fcd123.key P.S0 P.w (P.depth sc) (fun v' hv' => P.w_over v' hv') v hv
