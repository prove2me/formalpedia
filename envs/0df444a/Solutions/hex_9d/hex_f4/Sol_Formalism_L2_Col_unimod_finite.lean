-- Prove2me | solution 1 for Formalism.L2.Col.unimod_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:51.652189+00:00
-- url     : https://prove2.me/submissions/40bad110-891c-4c9b-a54a-fbfece09a9e6

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_0a.hex_aa.Thm_Formalism_L2_Col_hStd_pos
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6c.hex_2f.Thm_Formalism_HermitianLatticesTheory_classSetFinite_core
import Theorems.hex_99.hex_25.Thm_Formalism_HermitianLatticesTheory_final_finIntermediate
import Theorems.hex_00.hex_b1.Thm_Formalism_HermitianLatticesTheory_final_isomOfTrace
import Theorems.hex_52.hex_a1.Thm_Formalism_HermitianLatticesTheory_final_shortVectors
import Theorems.hex_e5.hex_b5.Thm_Formalism_HermitianLatticesTheory_final_traceReal
import Theorems.hex_93.hex_a2.Thm_Formalism_HermitianLatticesTheory_genusCovolBound_covol_le
import Theorems.hex_be.hex_e9.Thm_Formalism_HermitianLatticesTheory_genusCovolBound_discr
import Theorems.hex_74.hex_45.Thm_Formalism_HermitianLatticesTheory_genusCovolBound_trace_int
import Theorems.hex_21.hex_ac.Thm_Formalism_L2_Col_hStd_isSymm
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (hE : PosStar E) (n : ℕ) :
    ∃ s : Finset (Submodule (𝓞 E) (Sp E n)),
      (∀ N ∈ s, Submodule.IsLattice E N ∧ IsUnimodular (hStd E n) N) ∧
      ∀ M, Submodule.IsLattice E M → IsUnimodular (hStd E n) M →
        ∃ N ∈ s, ∃ g ∈ UF E n, gmap g N = M := by
  have hpos := hStd_pos hE (n := n)
  obtain ⟨m, ι, hι, hmul, hlat⟩ := final_traceReal E (Sp E n) (hStd E n) hStd_isSymm hpos
  set h := hStd E n with hh
  set e : ℤ := NumberField.discr E with he
  have he0 : e ≠ 0 := NumberField.discr_ne_zero E
  have ecast : ((e.natAbs ^ 2 : ℕ) : E) = ((e : E)) * (e : E) := by
    have h0 : ((e.natAbs ^ 2 : ℕ) : ℤ) = e * e := by rw [Nat.cast_pow, Int.natAbs_sq, sq]
    rw [← Int.cast_natCast, h0, Int.cast_mul]
  obtain ⟨s, hs1, hs2⟩ := classSetFinite_core final_shortVectors final_finIntermediate
    final_isomOfTrace h hpos m ι hι hmul 1 one_pos (Real.sqrt (((e.natAbs ^ 2 : ℕ) : ℝ) ^ m))
    {M | Submodule.IsLattice E M ∧ IsUnimodular h M}
    (by
      rintro M ⟨-, hM⟩ x hx y hy
      rw [Nat.cast_one, one_mul]
      rw [← hM] at hy
      exact (mem_dual M y).1 hy x hx)
    (fun M hM => hlat M hM.1)
    (by
      rintro M ⟨-, hM⟩ _ _
      apply genusCovolBound_covol_le h m ι hι M (e.natAbs ^ 2)
        (pow_pos (Int.natAbs_pos.mpr he0) 2)
      have hdualmem : ∀ y, (∀ x ∈ M, ∃ z : ℤ, Algebra.trace ℚ E (h x y) = z) →
          ((e : E) • y) ∈ dual h M := by
        intro y hy
        rw [mem_dual]
        intro x hx
        rw [LinearMap.map_smul, smul_eq_mul]
        apply genusCovolBound_discr
        intro r
        obtain ⟨s, hs'⟩ := star_range r
        obtain ⟨z, hz⟩ := hy (s • x) (M.smul_mem s hx)
        refine ⟨z, ?_⟩
        rw [← hz]
        congr 1
        rw [← algebraMap_smul E s x, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          starRingEnd_apply, hs', star_star, mul_comm]
      intro y y' hy hy'
      have h1 := hdualmem y hy
      rw [hM] at h1
      have hm := (mem_dual M _).1 (hdualmem y' hy') _ h1
      have key : h ((e : E) • y) ((e : E) • y') =
          algebraMap ℚ E ((e.natAbs ^ 2 : ℕ) : ℚ) * h y y' := by
        rw [map_natCast, ecast]
        simp only [LinearMap.map_smulₛₗ₂, LinearMap.map_smul, starRingEnd_apply, star_intCast,
          smul_eq_mul]
        ring
      rw [key] at hm
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp hm
      obtain ⟨z, hz⟩ := genusCovolBound_trace_int r
      refine ⟨z, ?_⟩
      rw [← hz, hr, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul])
  exact ⟨s, hs1, fun M h1 h2 => hs2 M ⟨h1, h2⟩⟩
end Formalism.L2.Col
