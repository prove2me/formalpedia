-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gfSat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:52:52.737705+00:00
-- url     : https://prove2.me/submissions/1c6e3289-00f8-4f3d-989f-d3126f5337cd

import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Theorems.hex_85.hex_82.Thm_PI_UnitaryGroupMassFormula_GsFr_N_Xsp
import Theorems.hex_e5.hex_a7.Thm_PI_UnitaryGroupMassFormula_GsFr_N_wb
import Theorems.hex_7e.hex_93.Thm_Formalism_FourierDecayAlt_P_C2x7_one_mem_UW
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_67.hex_56.Thm_Formalism_QuantumDeterminants_diagonal_inverse_holds
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_57.hex_79.Thm_PI_PolynomialProperness_one_mem_UW
import Theorems.hex_1c.hex_5d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_one_mem_UW
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_0c.hex_61.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_one_mem_UW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (hO : SatOm) (hO' : SatOm') : GfSat := by
  intro k r z z' hk hr hz hz' D0 y hy n hn n' hn'
  obtain ⟨hyG, hyP, ⟨t, ht, hom⟩, ⟨t', ht', hom'⟩, hiso⟩ := hy
  have Nc := Formalism.FourierDecayAlt.P.unipotent_radical_closed k r
  have hSn : n ∈ Sset k r z := ⟨1, one_mem_UW z, n, hn, (one_mul n).symm⟩
  have hSn' : n' ∈ Sset k r z' := ⟨1, one_mem_UW z', n', hn', (one_mul n').symm⟩
  have hGV : n * y * n' ∈ B.GV k r := by
    have h1 := Formalism.QuantumDeterminants.WeylGroupFacts.uh_mul hn.1 hyG
    exact Formalism.QuantumDeterminants.WeylGroupFacts.uh_mul h1 hn'.1
  have hGf : Gf k r z z' (n * y * n') = Gf k r z z' y := by
    simp only [Gf, Formalism.QuantumDeterminants.diagonal_inverse_holds k r z z' hz.1 hz'.1 n hSn n' hSn' y]
  refine ⟨hGV, by rw [hGf]; exact hyP, ⟨t, ht, ?_⟩, ⟨t', ht', ?_⟩, ?_⟩
  · rw [hO k r z z' hk hr hz hz' y hyG hyP n hn n' hn']; exact hom
  · rw [hO' k r z z' hk hr hz hz' y hyG hyP n hn n' hn']; exact hom'
  · intro u hu
    have hUw : inWb k r u := ((D0.isotropic_subspace_eq_primed u).1 hu).1.1
    obtain ⟨v, hv, v', hv', he⟩ := hiso u hu
    have hni := Nc.inv_mem n' hn'
    have hnu := Nc.unit n' hn'
    refine ⟨n *ᵥ (u + v) - u, ?_, n'⁻¹ *ᵥ (u + v') - u, ?_, ?_⟩
    · have : n *ᵥ (u + v) - u = (n *ᵥ u - u) + n *ᵥ v := by rw [mulVec_add]; abel
      rw [this]
      exact Submodule.add_mem _ (N_wb hn hUw) (N_Xsp hn hv)
    · have : n'⁻¹ *ᵥ (u + v') - u = (n'⁻¹ *ᵥ u - u) + n'⁻¹ *ᵥ v' := by rw [mulVec_add]; abel
      rw [this]
      exact Submodule.add_mem _ (N_wb hni hUw) (N_Xsp hni hv')
    · have e1 : u + (n'⁻¹ *ᵥ (u + v') - u) = n'⁻¹ *ᵥ (u + v') := by abel
      rw [e1, ← mulVec_mulVec, ← mulVec_mulVec,
        show n' *ᵥ (n'⁻¹ *ᵥ (u + v')) = u + v' by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hnu, one_mulVec], he]
      abel
end PI.UnitaryGroupMassFormula.GsFr
