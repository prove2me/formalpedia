-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.semilinear_case_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:09.177127+00:00
-- url     : https://prove2.me/submissions/9005934a-4b3c-4b84-9157-a20e13cb2496

import Definitions.hex_43.hex_9b.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatementA
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Definitions.hex_fe.hex_24.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_RegulatorQuotientCaseA
import Theorems.hex_76.hex_e0.Thm_Formalism_RepresentationBoundsCohomology_N1_affineLine_localAcyclicity_of_strictHenselian_points
import Theorems.hex_9b.hex_1f.Thm_Formalism_RepresentationBoundsCohomology_N1_consequence_four_local
import Theorems.hex_09.hex_62.Thm_Formalism_RepresentationBoundsCohomology_N1_consequence_two_global


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatSemiA := by
  intro ℓ _ A R _ _ _ _ B M D P _ _ _ _ _ _ _ _ W dd u c jumps ρ κ _ t γR locA loc γl n a hGQ hdd
    hγt hmod hbij hγls hlocs hlocγ hQt hXu hc hP4 hP4e hP5 hj d hd
  choose hXunit r₀ hr₀ using hXu
  choose πi hπi using fun x => (hXunit x).exists_left_inv
  let dl : ρ → P →ₗ[ℤ_[ℓ]] P := fun x =>
    (DistribSMul.toLinearMap ℤ_[ℓ] P (πi x)).comp (γl x - LinearMap.id)
  have hdl : ∀ x v, dl x v = πi x • (γl x v - v) := fun _ _ => rfl
  have hdl' : ∀ x v, locA x B.X • dl x v = γl x v - v := by
    intro x v
    rw [hdl, smul_smul, mul_comm, hπi, one_smul]
  have hddNQ : ∀ d, (∃ k : ℕ, B.Q ^ k • d ∈ W.N) → ∃ k : ℕ, B.Q ^ k • dd d ∈ W.N := by
    rintro d ⟨k, hk⟩
    obtain ⟨x', hx', h⟩ := affineLine_localAcyclicity_of_strictHenselian_points ℤ_[ℓ] A B M D W k hGQ d hk
    refine ⟨k, ?_⟩
    have : dd d = x' := by
      have h0 : B.X • (dd d - x') = 0 := by rw [smul_sub, hdd, h, sub_self]
      exact sub_eq_zero.1 (W.X_inj _ h0)
    rw [this]
    exact hx'
  have hlocd : ∀ x v, (∃ k : ℕ, B.Q ^ k • v ∈ W.N) → loc x (dd v) = dl x (loc x v) := by
    intro x v hv
    rw [hdl, ← hlocγ x v hv, ← map_sub, ← hdd, hlocs x _ _ (hddNQ v hv), smul_smul, hπi, one_smul]
  have hc' : ∀ b : ℤ, -(ℓ : ℤ_[ℓ]) * c b = ((u ^ (-b) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
    intro b
    linear_combination (-1 : ℤ_[ℓ]) * hc b
  let Ll : ρ → Submodule ℤ_[ℓ] P :=
    fun x => (Submodule.span R (Set.range (n x))).restrictScalars ℤ_[ℓ]
  let Ly : ρ → Submodule ℤ_[ℓ] P := fun x =>
    ((Submodule.span R (Set.range (n x))).comap
      (t ^ M • (LinearMap.id : P →ₗ[R] P))).restrictScalars ℤ_[ℓ]
  refine consequence_two_global ℤ_[ℓ] A D W.N dd B.Q M _ ρ (fun _ => P) loc dl Ll Ly hlocd hP5 hddNQ ?_ ?_ d hd
  · intro d hd x
    obtain ⟨v, hv, hQ⟩ := hQt x
    obtain ⟨vi, hvi⟩ := hv.exists_left_inv
    show t ^ M • loc x d ∈ Submodule.span R (Set.range (n x))
    have h1 := hP4 x _ hd
    rw [hlocs x _ d ⟨M, hd⟩, map_pow, hQ, mul_pow, mul_smul] at h1
    have h2 : t ^ M • loc x d = vi ^ M • (v ^ M • t ^ M • loc x d) := by
      rw [smul_smul, ← mul_pow, hvi, one_pow, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
  · intro x v hv
    exact consequence_four_local ℤ_[ℓ] R P t (locA x B.X) (r₀ x) u (-(ℓ : ℤ_[ℓ])) γR (γl x) (dl x) κ (n x) (a x)
      c M (eigSet jumps M) hγt (hγls x) hmod hbij (hXunit x) (hr₀ x) (hdl' x) hc' (hP4e x)
      (fun k j hj' => Finset.mem_image.2 ⟨(a x k, j), Finset.mem_product.2 ⟨hj x k, hj'⟩, rfl⟩) v hv
end Formalism.RepresentationBoundsCohomology.JN
