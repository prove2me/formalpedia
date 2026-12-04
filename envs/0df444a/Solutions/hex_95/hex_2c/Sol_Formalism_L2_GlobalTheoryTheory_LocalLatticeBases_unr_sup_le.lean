-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.unr_sup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:54:51.817986+00:00
-- url     : https://prove2.me/submissions/2525c37a-ebd2-4288-badf-a0576fab4da9

import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_81.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocW
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
import Theorems.hex_03.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_exists_smul_eq_smul_of_mem_ideal_smul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_09.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mem_locP
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {n : ℕ} (A : AtTTied u) (v : (D.mem u).A.vT) (L : Submodule (𝓞 D.host.E) (Fin n → D.host.E))
    (z z' : Fin n → D.host.E) (hzz : ∃ t : 𝓞 D.host.E, t ∉ A.Pv v ∧ t • (z - z') ∈ A.Pv v • L) :
    Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (L ⊔ Submodule.span (𝓞 D.host.E) {(((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • z}) ≤
      Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (L ⊔ Submodule.span (𝓞 D.host.E) {(((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • z'}) := by
  obtain ⟨t, ht, htz⟩ := hzz
  obtain ⟨s, hs, y, hy, e⟩ := exists_smul_eq_smul_of_mem_ideal_smul A v L _ htz
  have hT0 : (((D.mem u).A.T : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (D.mem u).A.T_prime.ne_zero

  have key : (s * t) • ((((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • z) =
      (s * t) • ((((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • z') + y := by
    have e' : (s * t) • (z - z') = (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • y := by rw [mul_smul, e]
    have e2 : (s * t) • z = (s * t) • z' + (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • y := by
      rw [← e', smul_sub]; abel
    have e3 : (((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • ((((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • y) = y := by
      rw [show ((((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • y) = (((D.mem u).A.T : ℕ) : D.host.E) • y from
        (Nat.cast_smul_eq_nsmul (𝓞 D.host.E) _ y).trans (Nat.cast_smul_eq_nsmul D.host.E _ y).symm]
      rw [smul_smul, inv_mul_cancel₀ hT0, one_smul]
    rw [smul_comm (s * t) ((((D.mem u).A.T : ℕ) : D.host.E)⁻¹) z, e2, smul_add, e3,
      smul_comm ((((D.mem u).A.T : ℕ) : D.host.E)⁻¹) (s * t) z']
  intro x hx
  obtain ⟨r, hr, hrx⟩ := (rlv_mem_locP _ _ _).1 hx
  obtain ⟨l, hl, w, hw, ex⟩ := Submodule.mem_sup.1 hrx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  refine (rlv_mem_locP _ _ _).2 ⟨s * t * r, ?_, ?_⟩
  · exact fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim
      (fun h' => (Ideal.IsPrime.mem_or_mem inferInstance h').elim hs ht) hr
  · rw [mul_smul, ← ex, smul_add, smul_comm (s * t) a, key, smul_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (L.smul_mem _ hl)) ?_
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_left (L.smul_mem _ hy))
    refine Submodule.mem_sup_right ?_
    rw [smul_comm a (s * t)]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
