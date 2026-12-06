-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.TC.Ker.cont
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:42:11.152984+00:00
-- url     : https://prove2.me/submissions/3741a5bb-ad61-4a11-ac38-9b8ddda4f450

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_68.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstAn
import Theorems.hex_3a.hex_2f.Thm_GlobalTheory_ThK_Dbl_TC_Ker_bd
import Theorems.hex_92.hex_ca.Thm_GlobalTheory_ThK_Dbl_TC_Ker_meas
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n' d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
attribute [local instance] GlobalTheory.ThK.Dbl.TC.borelU
attribute [local instance] GlobalTheory.ThK.Dbl.TC.topU
variable {θ : UA σ X.J → UA σ W.J → ℂ} {φ : UA σ W.J → ℂ} {μ : Measure (UA σ W.J)} {D : Set (UA σ W.J)}
theorem solution [LocallyCompactSpace (UA σ X.J)] [FirstCountableTopology (UA σ X.J)]
    (hb : ∀ Ω : Set (UA σ X.J), IsCompact Ω → ∃ C : ℝ≥0, ∀ g ∈ Ω, ht g ≤ C) (hθ : Ker θ) (hφ : IsRapid φ) (hD : μ D < ⊤) :
    Continuous fun g => pet μ D φ (θ g) := by
  obtain ⟨K, k, h0, hK⟩ := hθ.bd hφ
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨Ω, hΩ, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨C, hC⟩ := hb Ω hΩ
  refine continuousAt_of_dominated (bound := fun _ => K * (C : ℝ) ^ k) (Eventually.of_forall (hθ.meas hφ)) ?_
    (integrableOn_const hD.ne) (Eventually.of_forall fun h => ?_)
  · filter_upwards [hg] with x hx
    refine Eventually.of_forall fun h => (hK x h).trans ?_
    have : (ht x : ℝ) ≤ C := hC x hx
    gcongr
  · exact (continuous_const.mul (hθ.1.comp (Continuous.prodMk_left h)).star).continuousAt
