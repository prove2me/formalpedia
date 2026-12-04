-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.up_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:47:56.373516+00:00
-- url     : https://prove2.me/submissions/a187763e-3669-4da5-8562-642aecd5d5e9

import Definitions.hex_7c.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntInvOfLoc
import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_79.hex_48.Thm_PI_UnitaryGroupMassFormula_IAT_unif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal Matrix IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.UG
variable {D : D7} {u : D.what₂.Word}
theorem solution (A : AtTTied u) (v : (D.mem u).A.vT) (L : Submodule (𝓞 D.host.E) (Fin (D.R.N 0) → D.host.E))
    (z : Fin (D.R.N 0) → D.host.E) (hz : z ∈ L) (p : 𝓞 D.host.E) (hp : p ∈ A.Pv v) (x : Fin (D.R.N 0) → D.host.E)
    (hx : x ∈ Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (L ⊔ Submodule.span (𝓞 D.host.E) {(((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • z})) :
    p • x ∈ Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) L := by
  change ∃ s ∈ (A.Pv v).primeCompl, s • x ∈
    (L ⊔ Submodule.span (𝓞 D.host.E) {(((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • z}) at hx
  show ∃ s ∈ (A.Pv v).primeCompl, s • (p • x) ∈ L
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨l, hl, y, hy, hly⟩ := Submodule.mem_sup.mp hsx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨s', hs', t, hpt⟩ := unif A v p hp
  refine ⟨s' * s, (A.Pv v).primeCompl.mul_mem hs' hs, ?_⟩
  have e : (s' * s) • (p • x) = (s' * p) • (s • x) := by
    rw [smul_smul, smul_smul, mul_right_comm]
  rw [e, ← hly, smul_add]
  refine L.add_mem (L.smul_mem _ hl) ?_
  by_cases hT0 : (((D.mem u).A.T : ℕ) : D.host.E) = 0
  · rw [hT0, _root_.inv_zero, zero_smul, smul_zero, smul_zero]
    exact L.zero_mem
  · have hc : algebraMap (𝓞 D.host.E) D.host.E (s' * p) =
        (((D.mem u).A.T : ℕ) : D.host.E) * algebraMap (𝓞 D.host.E) D.host.E t := by
      rw [mul_comm s' p, hpt, map_mul, map_natCast]
    have key : (s' * p) • (a • ((((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • z)) = (a * t) • z := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      simp only [Algebra.smul_def]
      rw [hc, map_mul]
      have hTT : (((D.mem u).A.T : ℕ) : D.host.E) * (((D.mem u).A.T : ℕ) : D.host.E)⁻¹ = 1 :=
        mul_inv_cancel₀ hT0
      linear_combination (algebraMap (𝓞 D.host.E) D.host.E a * algebraMap (𝓞 D.host.E) D.host.E t * z i) * hTT
    rw [key]
    exact L.smul_mem _ hz
