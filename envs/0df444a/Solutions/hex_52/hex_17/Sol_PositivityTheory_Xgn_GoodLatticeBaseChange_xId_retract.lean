-- Prove2me | solution 1 for PositivityTheory.Xgn.GoodLatticeBaseChange.xId_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:49:26.668777+00:00
-- url     : https://prove2.me/submissions/84bdb8f3-d4c2-4cc9-8aa5-65a60b3214b2

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Theorems.hex_ae.hex_40.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_vanSub
import Theorems.hex_f2.hex_3c.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_xId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GoodLatticeBaseChange
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
variable {F : Type} [Zero F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (p : ℕ)
namespace PositivityTheory.Xgn.GoodLatticeBaseChange
theorem _root_.solution [One F] (χ : F → Ω) (h1 : χ 1 = 1) (i : Fin n)
    (hV : Summand D.M (vanSub Ω F n ((i : ℕ) + 1))) (hC : Summand D.M (charSub χ i)) :
    ∃ (j : Ω →ₗ[Ω] ((Fin n → F) → Ω)) (π : ((Fin n → F) → Ω) →ₗ[Ω] Ω), (∀ c, π (j c) = c) ∧
      (∀ c ∈ D.xId χ i, j c ∈ D.M) ∧ (∀ v ∈ D.M, π v ∈ D.xId χ i) ∧
      (∀ v ∈ vanSub Ω F n ((i : ℕ) + 1), π v = 0) ∧ π (fun x => χ (x i)) = 1 := by
  obtain ⟨ρ, a1, a2, a3⟩ := hV
  obtain ⟨σ, b1, b2, b3⟩ := hC
  let e : (Fin n → F) → Ω := fun x => χ (x i)
  let pt : Fin n → F := Pi.single i 1
  have hpt : ∀ v ∈ vanSub Ω F n ((i : ℕ) + 1), v pt = 0 := fun v hv =>
    (mem_vanSub _ v).1 hv pt fun j hj => Pi.single_eq_of_ne (fun h => by subst h; omega) _
  have he : e pt = 1 := by simp [e, pt, h1]
  have hle : ∀ v ∈ vanSub Ω F n ((i : ℕ) + 1), v ∈ charSub χ i := fun v hv =>
    Submodule.mem_sup_left hv
  have hec : e ∈ charSub χ i := Submodule.mem_sup_right (Submodule.subset_span rfl)
  let π : ((Fin n → F) → Ω) →ₗ[Ω] Ω := LinearMap.proj pt ∘ₗ σ
  have hπ : ∀ v, π v = σ v pt := fun _ => rfl
  have hπ0 : ∀ v ∈ vanSub Ω F n ((i : ℕ) + 1), π v = 0 := fun v hv => by
    rw [hπ, b2 v (hle v hv), hpt v hv]
  have hπ1 : π e = 1 := by rw [hπ, b2 e hec, he]
  refine ⟨(LinearMap.id - ρ) ∘ₗ LinearMap.toSpanSingleton Ω _ e, π, fun c => ?_, fun c hc => ?_,
    fun v hv => ?_, hπ0, hπ1⟩
  · show π (c • e - ρ (c • e)) = c
    rw [map_sub, hπ0 _ (a1 _), map_smul, hπ1, sub_zero, smul_eq_mul, mul_one]
  · obtain ⟨m, hm, v, hv, h⟩ := (mem_xId D χ i c).1 hc
    show c • e - ρ (c • e) ∈ D.M
    have h' : c • e = m + v := h.symm
    rw [h', map_add, a2 v hv, add_sub_add_right_eq_sub]
    exact D.M.sub_mem hm (a3 m hm)
  · obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.1 (b1 v)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hc : π v = c := by
      rw [hπ, ← h]
      show y pt + c * e pt = c
      rw [hpt y hy, he, zero_add, mul_one]
    rw [hc, mem_xId]
    exact ⟨σ v, b3 v hv, -y, Submodule.neg_mem _ hy, by rw [← h]; abel⟩
end PositivityTheory.Xgn.GoodLatticeBaseChange
