-- Prove2me | solution 1 for GlobalTheory.Cyc.ClassBound.mem_HfD_of_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:15:12.855424+00:00
-- url     : https://prove2.me/submissions/6cb9abd4-0e55-47d7-ac8f-15a169f22957

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHypStatement
import Definitions.hex_a9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotientStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Cocycle
import Definitions.hex_c5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCocTmulOne
import Definitions.hex_92.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContractEquivariant
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExpStarZeroNear
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryBcrisOfDualExponentialZeroStatement
import Definitions.hex_3b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemHfDOfRestriction
import Definitions.hex_9a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLayerIff
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_63.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionClassBound
import Theorems.hex_70.hex_09.Thm_GlobalTheory_Cyc_ClassBound_actVB_sum_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5e.hex_37.Thm_GlobalTheory_Cyc_LayerGroup_layer_group
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d7.hex_5b.Thm_GlobalTheory_pow_smul_mem_HfD_of_restriction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1600000
namespace GlobalTheory.Cyc.ClassBound
theorem _root_.solution (P : LocPrime l) (K LL : FinExt l) (s : ℕ) (hK : K.1 ≤ Ks K s)
    (V : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (c : GQ l → ℚ_[l])
    (hV : ∀ (g : ↥(GK K)) (x : V.V), V.ρ g x = c g • x) {n : ℕ}
    (w : Module.Basis (Fin n) ℚ_[l] V.V) (hw : ∀ x : V.V, x ∈ V.L.T ↔ ∀ i, ‖w.repr x i‖ ≤ 1)
    (hwc : Continuous w.equivFun.symm) (f₀ : ↥(GK K) → V.V)
    (hf₀ : ∀ g h, f₀ (g * h) - (f₀ g + V.ρ g (f₀ h)) ∈ V.L.T) (z : Fin n → GQ l → ℚ_[l])
    (hz : ∀ i, CocOn (Gj K s) (fun σ y => c σ * y) Set.univ (z i)) (x : Fin n → P.R.B)
    (hx : ∀ i, ∀ σ ∈ Gj K s, algebraMap ℚ_[l] P.R.B (z i σ) = c σ • P.actQ σ (x i) - x i)
    (hzf : ∀ i (g : ↥(GK K)), (g : GQ l) ∈ Gj K s → ‖z i g - w.repr (f₀ g) i‖ ≤ 1) :
    (fun g => (l ^ (padicValNat l (Module.finrank ℚ_[l] ↥(Ks K s)) -
      padicValNat l (Module.finrank ℚ_[l] ↥K.1)) : ℕ) •
        (Submodule.Quotient.mk (f₀ g) : V.V ⧸ V.L.T)) ∈ HfD (P.PD K) V.L := by
  obtain ⟨hN, hF, hO, hI⟩ := GlobalTheory.Cyc.LayerGroup.layer_group l K s hK
  refine GlobalTheory.pow_smul_mem_HfD_of_restriction l P K LL V ((Gj K s).subgroupOf (GK K)) hO
    (fun g => w.equivFun.symm fun i => z i g) f₀ ?_ ?_ ⟨∑ i, w i ⊗ₜ[ℚ_[l]] x i, ?_⟩ hf₀ ?_ _ hI.le
  · refine hwc.comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact (hz i).1.comp continuous_subtype_val.continuousOn fun g hg => hg
  · intro g hg h hh
    rw [hV, ← map_smul, ← map_add]
    congr 1
    funext i
    exact (hz i).2.2 g hg h hh
  · intro h hh
    exact actVB_sum_tmul (P.PD K) V.ρ w x h (c h) (hV h) _ fun i => by
      rw [P.PD_actB]; exact hx i h hh
  · intro h hh
    refine (hw _).2 fun i => ?_
    have h1 : ∀ (a : Fin n → ℚ_[l]) (v : V.V),
        w.repr (w.equivFun.symm a - v) i = a i - w.repr v i := fun a v => by
      rw [map_sub w.repr, Finsupp.sub_apply, ← w.equivFun_apply, LinearEquiv.apply_symm_apply]
    exact (congrArg norm (h1 _ _)).le.trans (hzf i h hh)
end GlobalTheory.Cyc.ClassBound
