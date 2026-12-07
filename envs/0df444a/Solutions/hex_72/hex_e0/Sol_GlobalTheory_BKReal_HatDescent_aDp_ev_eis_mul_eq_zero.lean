-- Prove2me | solution 1 for GlobalTheory.BKReal.HatDescent.aDp_ev_eis_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:21.747403+00:00
-- url     : https://prove2.me/submissions/a05e1f6c-530c-4df4-b72f-8a4c87bfd59b

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_7c.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsEqAlgebraMapAddPowMul
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealPowerMembershipDivisible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_5e.Thm_GlobalTheory_BKReal_PiSys_span_ev_eis
import Theorems.hex_42.hex_37.Thm_GlobalTheory_MemLoc_exists_zeta_eps
import Theorems.hex_d8.hex_7e.Thm_GlobalTheory_MemLoc_filtration_eq_xi_pow
import Theorems.hex_13.hex_1c.Thm_GlobalTheory_MemLoc_ker_theta_eq_span_xi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.HatDescent
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.BKReal.HatDescent
theorem _root_.solution {a e : ℕ} [NeZero a] [NeZero e] (ϖ : PiSys l e) (y : Per.BdRp l)
    (hy : GlobalTheory.MemLoc.aDp l (ϖ.ev a (eis l a e)) * y = 0) : y = 0 := by
  obtain ⟨ζ, ε, h0, -, h1, hr⟩ := GlobalTheory.MemLoc.exists_zeta_eps l
  have he : ε.untilt = 1 := Subtype.ext (by
    have := hr 0
    rw [h0, map_one] at this
    exact this)
  have hE : GlobalTheory.MemLoc.IsEps ε := ⟨he, fun hh => h1 (by
    apply (algebraMap (Om l) ℂ_[l]).injective
    rw [← hr 1, map_one]
    exact congrArg Subtype.val hh)⟩
  have hxi : GlobalTheory.MemLoc.xi ε ∈ Ideal.span {ϖ.ev a (eis l a e)} := by
    rw [ϖ.span_ev_eis a, GlobalTheory.MemLoc.ker_theta_eq_span_xi hE]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hxi
  refine (GlobalTheory.MemLoc.filtration_eq_xi_pow l ε hE).2.1 y ?_
  rw [← hc, map_mul, mul_assoc, hy, mul_zero]
end GlobalTheory.BKReal.HatDescent
