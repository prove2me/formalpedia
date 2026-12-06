-- Prove2me | solution 1 for GlobalTheory.ThetaSupport.exists_const
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:37:45.463672+00:00
-- url     : https://prove2.me/submissions/a35eac32-24f7-44ee-8584-66ece3ded6c0

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_de.hex_c0.Thm_GlobalTheory_SplitChart_chart_comp
import Theorems.hex_5b.hex_07.Thm_GlobalTheory_ThetaSupport_char_trace
import Theorems.hex_f2.hex_cf.Thm_GlobalTheory_ThetaSupport_exists_chart_levels
import Theorems.hex_42.hex_7a.Thm_GlobalTheory_ThetaSupport_exists_edge
import Theorems.hex_20.hex_a0.Thm_GlobalTheory_ThetaSupport_psiV_add
import Theorems.hex_11.hex_f8.Thm_GlobalTheory_ThetaSupport_psiV_natCast
import Theorems.hex_2d.hex_d0.Thm_GlobalTheory_ThetaSupport_symplO_vecMulVec
import Theorems.hex_70.hex_38.Thm_GlobalTheory_ThetaSupport_val_lt_one_of_mem
import Theorems.hex_97.hex_40.Thm_GlobalTheory_ThetaSupport_val_row_lt
import Theorems.hex_a3.hex_9e.Thm_GlobalTheory_ThetaSupport_val_sub_lt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.BesselData
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end GlobalTheory.IndefiniteRowSideFullHecke.BesselData
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.ThetaSupport
open GlobalTheory.IdemModTwo GlobalTheory.SplitHecke
variable {D : D7}
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
variable {π : AE D →+* Fv D.host.F v} {PP : Pl D.host.E}
set_option maxHeartbeats 1000000
theorem solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) (S T : HSp D)
    (βS : GL (Fin S.rank) (Datum.EAf D)) (βT : GL (Fin T.rank) (Datum.EAf D)) (he : Formalism.L2.NTheta.IsIdemAt e PP)
    (c : Fin T.rank → AE D) (hc : ∃ i, e * c i ≠ 0) (hr : T.rank ≤ S.rank) :
    ∃ (l : Fin S.rank → AE D) (ζ : ℂ) (n : ℕ), 0 < n ∧ ζ ≠ 1 ∧ ζ ^ n = 1 ∧ (∀ a, e * l a = l a) ∧
      ∀ t, IsIntM (frMapAdj S T βS βT t) → topL T.rank (redM PP (frMapAdj S T βS βT t)) = 1 →
        ψ (symplO S T t (vecMulVec c l)) = ζ := by
  obtain ⟨v, hv⟩ := (isSplitIdem_iff e).1 he.1
  have hπ := GlobalTheory.SplitChart.chart_comp hv
  set π := GlobalTheory.SplitChart.comp hv with hπdef
  obtain ⟨φ, hφ, hres⟩ := exists_chart_levels he hπ
  obtain ⟨x, hx, hx'⟩ := exists_edge hψ v
  let d : Fin T.rank → Fv D.host.F v := (βT⁻¹).val.map φ *ᵥ (π ∘ c)
  have hd : βT.val.map φ *ᵥ d = π ∘ c := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one, Matrix.one_mulVec]
  obtain ⟨i₀, hi₀⟩ := hc
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => Valued.v (d i)) ⟨i₀, Finset.mem_univ _⟩
  have hj0 : d j ≠ 0 := fun h => by
    have h0 : d = 0 := funext fun i => by
      have := hj i (Finset.mem_univ _)
      rwa [h, map_zero, le_zero_iff, map_eq_zero] at this
    rw [h0, Matrix.mulVec_zero] at hd
    exact hi₀ ((hπ.2.1 _).1 (congrFun hd i₀).symm)
  have hξ : π (incA D D.host.xi0) ≠ 0 :=
    (_root_.map_ne_zero (π.comp (incA D))).2 (GlobalTheory.IndefiniteRowSideFullHecke.BesselData.embedding_xi_zero_ne_zero D)
  let s : Fv D.host.F v := -(x / (π (incA D D.host.xi0) * d j))
  choose l₀ hl₀ using fun a => hπ.1 (s * φ ((βS⁻¹).val (Fin.castLE hr j) a))
  have hN : Ideal.absNorm PP.asIdeal ≠ 0 := fun h => PP.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hx0 : Valued.v x ≠ 0 := fun h => by
    rw [map_eq_zero] at h
    have := psiV_natCast ψ hv 0 x
    rw [Nat.cast_zero, zero_mul, pow_zero, ← h] at this
    exact hx this
  refine ⟨fun a => e * l₀ a, psiV D.host.F ψ v x, Ideal.absNorm PP.asIdeal, Nat.pos_of_ne_zero hN, hx, ?_,
    fun a => by rw [← mul_assoc, hv.1], fun t ht ht' => ?_⟩
  · rw [← psiV_natCast ψ hv]
    refine hx' _ ?_
    have := val_lt_one_of_mem he hπ (Ideal.absNorm_mem PP.asIdeal)
    have e1 : ((Ideal.absNorm PP.asIdeal : 𝓞 D.host.E) : D.host.E) = Ideal.absNorm PP.asIdeal :=
      map_natCast (algebraMap (𝓞 D.host.E) D.host.E) _
    rw [e1, map_natCast, map_natCast] at this
    rw [Valuation.map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hx0) this
  · have hU : (frMapAdj S T βS βT t).map φ = (βS⁻¹).val.map φ * (adj S T t).map π * βT.val.map φ := by
      have : (adj S T t).map π = ((adj S T t).map (toEAf D)).map φ := by
        exact Matrix.ext fun a b => (hφ _).symm
      rw [this, ← Matrix.map_mul, ← Matrix.map_mul]
      rfl
    have hrow := val_row_lt Valued.v ((frMapAdj S T βS βT t).map φ (Fin.castLE hr j)) d j hj0
      (fun i => hj i (Finset.mem_univ _)) (val_sub_lt φ hres hr ht ht' j)
    set z := (frMapAdj S T βS βT t).map φ (Fin.castLE hr j) ⬝ᵥ d with hz
    have h1 : π (l₀ ⬝ᵥ adj S T t *ᵥ c) = s * z := by
      have h2 : z = ((frMapAdj S T βS βT t).map φ *ᵥ d) (Fin.castLE hr j) := rfl
      rw [h2, hU, ← Matrix.mulVec_mulVec, hd, ← Matrix.mulVec_mulVec, RingHom.map_dotProduct]
      have h3 : π ∘ (adj S T t *ᵥ c) = (adj S T t).map π *ᵥ (π ∘ c) := funext fun a => RingHom.map_mulVec π _ _ a
      rw [h3]
      generalize (adj S T t).map π *ᵥ (π ∘ c) = w
      simp only [dotProduct, Matrix.mulVec, Function.comp_apply, hl₀, Matrix.map_apply, Finset.mul_sum, mul_assoc]
    rw [symplO_vecMulVec, char_trace ψ hv, ← hπdef, RingHom.map_neg, RingHom.map_mul, h1]
    have h5 : -(π (incA D D.host.xi0) * (s * z)) = x + x * ((z - d j) / d j) := by
      simp only [s]
      field_simp
      ring
    rw [h5, psiV_add ψ hv, hx' (x * _), mul_one]
    rw [Valuation.map_mul, map_div₀]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 hx0)
      ((div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hj0))).2 hrow)
