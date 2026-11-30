-- Prove2me | solution 1 for LevelTowerAlt.ip_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:18.201602+00:00
-- url     : https://prove2.me/submissions/8efa0785-5501-4712-a871-128d4dceb44b

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_8a.hex_d5.Thm_LevelTowerAlt_mem_eig
import Theorems.hex_13.hex_4c.Thm_LevelTowerAlt_emb_conj
import Theorems.hex_f0.hex_e2.Thm_LevelTowerAlt_ip_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution {s s' : 𝓞 E →+* ℂ} (h : s ≠ s') {x y : Fin g → ℂ} (hx : x ∈ eigSp R.B s)
    (hy : y ∈ eigSp R.B s') : R.ip x y = 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 h
  have h1 := ip_adj R a y x
  rw [mem_eig.1 hy, mem_eig.1 hx, ip_smul_right, ip_smul_left, emb_conj, Complex.conj_conj] at h1
  have h2 : (s a - s' a) * R.ip x y = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 ha)
end LevelTowerAlt
