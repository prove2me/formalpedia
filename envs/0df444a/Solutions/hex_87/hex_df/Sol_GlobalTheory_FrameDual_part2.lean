-- Prove2me | solution 1 for GlobalTheory.FrameDual.part2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:01:10.507369+00:00
-- url     : https://prove2.me/submissions/588db66c-2591-4d08-9de8-d7fc4329d64d

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfield
import Theorems.hex_91.hex_61.Thm_GlobalTheory_FrameDual_herm_mulVec
import Theorems.hex_f8.hex_06.Thm_GlobalTheory_FrameDual_memStd
import Theorems.hex_10.hex_32.Thm_GlobalTheory_FrameDual_cc_coe
import Theorems.hex_4e.hex_35.Thm_GlobalTheory_FrameDual_int_cc
import Theorems.hex_f2.hex_0f.Thm_GlobalTheory_FrameDual_uniform
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
open GlobalTheory GlobalTheory.FrameDual
open ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.FrameDual
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    {G : Matrix (Fin r) (Fin r) E} {Λ : Submodule (𝓞 E) (Fin r → E)} (hΛ : SelfDualLat G Λ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (P : GL (Fin r) E)
    (h2 : ∀ x ∈ Λ, ∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧
      algebraMap (maximalRealSubfield E) E s • ((P⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ x ∈
        GlobalTheory.AdelicU.stdLattice E r) (i j : Fin r) :
    ∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧ IsIntegral ℤ (algebraMap (maximalRealSubfield E) E s *
      (Formalism.UG.cT ((IsCMField.complexConj E).toAlgHom : E →+* E) (P : Matrix (Fin r) (Fin r) E) * Gᵀ *
        (P : Matrix (Fin r) (Fin r) E))⁻¹ i j) := by
  set Pm : Matrix (Fin r) (Fin r) E := (P : Matrix (Fin r) (Fin r) E) with hPm
  set Q : Matrix (Fin r) (Fin r) E := ((P⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) with hQ
  set σ : E →+* E := ((IsCMField.complexConj E).toAlgHom : E →+* E) with hσ
  set H := Formalism.UG.cT σ Pm * Gᵀ * Pm with hH
  have hPQ : Pm * Q = 1 := Units.mul_inv P
  have hQP : Q * Pm = 1 := Units.inv_mul P
  have hP : Pm.det ≠ 0 := by
    have := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have hdet : H.det ≠ 0 := by
    have hm : (Pm.map σ).det = σ Pm.det := by rw [RingHom.map_det]; rfl
    rw [hH, Matrix.det_mul, Matrix.det_mul, Formalism.UG.cT, Matrix.det_transpose, Matrix.det_transpose, hm]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero σ).2 hP) hΛ.2.1) hP
  obtain ⟨s₀, hs₀, hU⟩ := uniform hΛ.2.2.1 v Q h2
  set c₀ : E := algebraMap (maximalRealSubfield E) E s₀ with hc₀
  set w : Fin r → E := H⁻¹ *ᵥ Pi.single j 1 with hw
  have hHw : H *ᵥ w = Pi.single j 1 := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  set x : Fin r → E := Pm *ᵥ (c₀ • w) with hx
  have hxΛ : x ∈ Λ := by
    refine (hΛ.2.2.2.2 x).1 fun y hy => ?_
    have hy' : y = Pm *ᵥ (Q *ᵥ y) := by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    have e1 : herm G x y = herm G (Pm *ᵥ (c₀ • w)) (Pm *ᵥ (Q *ᵥ y)) := by rw [← hy']
    rw [e1, herm_mulVec, Matrix.mulVec_smul, hHw, smul_dotProduct, single_dotProduct, one_mul,
      smul_eq_mul]
    have e : cc (c₀ * (Q *ᵥ y) j) = c₀ * cc ((Q *ᵥ y) j) := by
      unfold cc
      rw [map_mul]
      congr 1
      exact cc_coe s₀
    rw [← e]
    exact int_cc (hU y hy j)
  obtain ⟨s', hs', hmem⟩ := h2 x hxΛ
  have hQx : Q *ᵥ x = c₀ • w := by rw [hx, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
  have hI := memStd.1 hmem i
  rw [hQx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hI
  have hwi : w i = H⁻¹ i j := by
    rw [hw, Matrix.mulVec_single_one]
    rfl
  refine ⟨s' * s₀, fun h => (v.isPrime.mem_or_mem h).elim hs' hs₀, ?_⟩
  rw [← hwi]
  convert hI using 1
  rw [hc₀]
  push_cast
  ring
end GlobalTheory.FrameDual
