-- Prove2me | solution 1 for GlobalTheory.T.kernel_theta_unitary_lattice_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:08:51.283387+00:00
-- url     : https://prove2.me/submissions/aaf1531e-19bc-41ab-ad0f-5816262a7cb0

import Mathlib
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Theorems.hex_36.hex_0b.Thm_Formalism_L2_Ker_embH_inj
import Theorems.hex_58.hex_c6.Thm_Formalism_L2_Ker_expS_cases
import Theorems.hex_96.hex_6b.Thm_Formalism_L2_Ker_exponent_set_conjugate
import Theorems.hex_4f.hex_53.Thm_Formalism_L2_Ker_half_periods_of_lattice
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec
import Theorems.hex_24.hex_c6.Thm_Formalism_L2_KerInert_RepComb_laFacts_of_adm
import Theorems.hex_7d.hex_3b.Thm_GlobalTheory_TwU_DatLoc_add_halfBO
import Theorems.hex_fb.hex_b5.Thm_GlobalTheory_TwU_KerMove_TT_mem_iff
import Theorems.hex_47.hex_d9.Thm_GlobalTheory_TwU_KerMove_admissible_pair_twist
import Theorems.hex_d2.hex_08.Thm_GlobalTheory_TwU_KerMove_alK_TT
import Theorems.hex_89.hex_0c.Thm_GlobalTheory_TwU_KerMove_eNat_fixed
import Theorems.hex_af.hex_dd.Thm_GlobalTheory_TwU_KerMove_exists_reps_symm
import Theorems.hex_58.hex_7b.Thm_GlobalTheory_TwU_KerMove_finIdx_of_adm
import Theorems.hex_e7.hex_59.Thm_GlobalTheory_TwU_KerMove_hK_TT
import Theorems.hex_f7.hex_1b.Thm_GlobalTheory_TwU_KerMove_homO_RR
import Theorems.hex_a9.hex_17.Thm_GlobalTheory_TwU_KerMove_homO_RR_inv
import Theorems.hex_8d.hex_51.Thm_GlobalTheory_TwU_KerMove_onV_TT
import Theorems.hex_22.hex_c5.Thm_GlobalTheory_TwU_KerMove_perO_map
import Theorems.hex_da.hex_2b.Thm_GlobalTheory_TwU_KerMove_repsOf_of_exists
import Theorems.hex_bf.hex_be.Thm_GlobalTheory_TwU_KerMove_tau_nonempty
import Theorems.hex_ef.hex_fb.Thm_GlobalTheory_TwU_KerMove_twO_map
import Theorems.hex_18.hex_6b.Thm_GlobalTheory_TwU_KerMove_xiL_transport
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.TwU
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section DatLocApi
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {a b : ℕ} {SS : Finset (HeightOneSpectrum (𝓞 D.host.E))} {cl : ℕ}
  {N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)} {N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)}
theorem DatLoc.invOn {Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ} (h : DatLoc D cc SS cl N N' Ξ) {ι : Type} [Fintype ι]
    (emb : ι → D.host.E →+* ℂ) (δ : ℂ) (hinj : Function.Injective (embH (a := a) (b := b) emb δ)) :
    InvOn (AC emb δ (aaOf D cc) SS N N' cl) (BC emb δ (aaOf D cc) SS N N' cl) (onV emb δ Ξ) := by
  have hon : ∀ x, onV emb δ Ξ (embH emb δ x) = Ξ x := by
    intro x
    have hx : ∃ y, embH emb δ y = embH emb δ x := ⟨x, rfl⟩
    unfold onV
    rw [dif_pos hx]
    exact congrArg Ξ (hinj hx.choose_spec)
  rintro _ ⟨x, -, rfl⟩ _ - ⟨m, hm, rfl⟩
  rw [← map_add, hon, hon]
  exact h.add_halfBO x m hm
end DatLocApi
end GlobalTheory.TwU
end
end
section
noncomputable section
namespace GlobalTheory.TwU.KerMove
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Conc
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a b : ℕ}
variable (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ)
  (N : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E a)) (N' : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E b))
theorem split_of_adm (B : Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hA : TaylorLogMetric.admitted D a b N N') (hcl : 0 < cl) (hSS : ∀ P ∈ SS, Formalism.L2.Col.conjPrime₂ P ∉ SS) :
    SplitHyp (hK D cc δ a b) (alK D cc δ a b) (halfA cc δ SS cl N N') (halfB cc δ SS cl N N') (lamK cc δ N N') := by
  have := tau_nonempty D
  have he1 : ∀ Q, expS SS Q = 1 ∨ expS SS Q = 0 ∨ expS SS Q = -1 := expS_cases SS
  have he2 : ∀ Q, (fun Q => -expS SS Q) Q = 1 ∨ (fun Q => -expS SS Q) Q = 0 ∨ (fun Q => -expS SS Q) Q = -1 := by
    intro Q
    have := he1 Q
    show -expS SS Q = 1 ∨ -expS SS Q = 0 ∨ -expS SS Q = -1
    omega
  have hconj1 : ∀ Q, expS SS (Formalism.L2.Col.conjPrime₂ Q) = -expS SS Q := exponent_set_conjugate D.host.E SS hSS
  have hconj2 : ∀ Q, (fun Q => -expS SS Q) (Formalism.L2.Col.conjPrime₂ Q) = -(fun Q => -expS SS Q) Q := by
    intro Q
    show -expS SS (Formalism.L2.Col.conjPrime₂ Q) = - -expS SS Q
    rw [hconj1 Q]
  exact half_periods_of_lattice D.host.E D.what₂.Tau a b (fun τ => TaylorLogMetric.embT D τ) δ D.host.d (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹ (aaOf D cc) SS N N' cl
    hδ0 hcl hSS hA.2.2.1.1 (laFacts_of_adm B hcc hδ hA)
    (laFacts_of_adm B hcc hδ (admissible_pair_twist cl N N' hA hcl _ he1 hconj1)) (laFacts_of_adm B hcc hδ (admissible_pair_twist cl N N' hA hcl _ he2 hconj2))
end Conc
end GlobalTheory.TwU.KerMove
end
end
section
noncomputable section
namespace GlobalTheory.TwU.KerMove
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Conc
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a b : ℕ}
variable (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ)
  (N : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E a)) (N' : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E b))
theorem kernel_theta_move_local (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hVec : B.VecP χ) (hEq : B.EqP χ) (hcl : 0 < cl) (hSS : ∀ Q ∈ SS, Formalism.L2.Col.conjPrime₂ Q ∉ SS)
    (Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ) (hA : TaylorLogMetric.admitted D a b N N') (hDat : GlobalTheory.TwU.DatLoc D cc SS cl N N' Ξ)
    (e : Matrix (Fin a) (Fin a) D.host.E) (e' : Matrix (Fin b) (Fin b) D.host.E) (he : e * star e = 1) (he' : e' * star e' = 1) :
    kerTh B χ SS cl (SDLat.smulLat e N) (SDLat.smulLat e' N') (fun x => Ξ (Matrix.toLin' (star e') ∘ₗ x ∘ₗ Matrix.toLin' e)) =
      TaylorLogMetric.pull D B.tor e e' (kerTh B χ SS cl N N' Ξ) := by
  classical
  have := tau_nonempty D
  have p1 : ∀ x ∈ perO (aaOf D cc) (SDLat.smulLat e N) (SDLat.smulLat e' N'), RR e e' x ∈ perO (aaOf D cc) N N' :=
    perO_map _ _ _ _ _ (RR e e') (homO_RR e e' he' N N')
  have p2 : ∀ x ∈ perO (aaOf D cc) N N', RR (star e) (star e') x ∈ perO (aaOf D cc) (SDLat.smulLat e N) (SDLat.smulLat e' N') :=
    perO_map _ _ _ _ _ (RR (star e) (star e')) (homO_RR_inv e e' he N N')
  have hΛ : ∀ v, TT cc δ e e' he he' v ∈ lamK cc δ N N' ↔ v ∈ lamK cc δ (SDLat.smulLat e N) (SDLat.smulLat e' N') :=
    TT_mem_iff e e' he he' _ _ p1 p2
  have hAh : ∀ v, TT cc δ e e' he he' v ∈ halfA cc δ SS cl N N' ↔ v ∈ halfA cc δ SS cl (SDLat.smulLat e N) (SDLat.smulLat e' N') :=
    TT_mem_iff e e' he he' _ _ (twO_map (RR e e') _ _ p1 cl _) (twO_map (RR (star e) (star e')) _ _ p2 cl _)
  have hBh : ∀ v, TT cc δ e e' he he' v ∈ halfB cc δ SS cl N N' ↔ v ∈ halfB cc δ SS cl (SDLat.smulLat e N) (SDLat.smulLat e' N') :=
    TT_mem_iff e e' he he' _ _ (twO_map (RR e e') _ _ p1 cl _) (twO_map (RR (star e) (star e')) _ _ p2 cl _)
  have hΛA : ∀ v, TT cc δ e e' he he' v ∈ lamK cc δ N N' ⊓ halfA cc δ SS cl N N' ↔
      v ∈ lamK cc δ (SDLat.smulLat e N) (SDLat.smulLat e' N') ⊓ halfA cc δ SS cl (SDLat.smulLat e N) (SDLat.smulLat e' N') := fun v => by
    rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf, hΛ, hAh]
  have hyp := split_of_adm SS cl N N' B hcc hδ hδ0 hA hcl hSS
  have hI := finIdx_of_adm (cc := cc) (δ := δ) SS cl N N' hA hcl
  have hθ := eNat_fixed N N' B χ hcc hδ hVec hA
  have hΦ : InvOn (halfA cc δ SS cl N N') (halfB cc δ SS cl N N') (onV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ Ξ) :=
    hDat.invOn (fun τ => TaylorLogMetric.embT D τ) δ (embH_inj _ hδ0)
  have hvec : B.eNat χ a b (SDLat.smulLat e N) (SDLat.smulLat e' N') = fun v => B.eNat χ a b N N' (TT cc δ e e' he he' v) :=
    (hEq.1 a b ⟨N, hA.2.2.1⟩ ⟨N', hA.2.2.2⟩ hA.1 hA.2.1 ⟨e, Matrix.mem_unitaryGroup_iff.2 he⟩
      ⟨e', Matrix.mem_unitaryGroup_iff.2 he'⟩).symm
  have hdat : onV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ (fun x => Ξ (Matrix.toLin' (star e') ∘ₗ x ∘ₗ Matrix.toLin' e)) =
      fun v => onV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ Ξ (TT cc δ e e' he he' v) :=
    funext (onV_TT hδ0 e e' he he' Ξ)
  funext z
  unfold kerTh thC xiV
  rw [hdat, hvec]
  exact xiL_transport (hK D cc δ a b) (alK D cc δ a b) (TT cc δ e e' he he') hyp (hK_TT e e' he he') (alK_TT e e' he he') hΛ hAh hBh
    (repsOf_spec _ _ hI.1) (repsOf_spec _ _ hI.2.1) (repsOf_spec _ _ hI.2.2)
    (repsOf_of_exists (exists_reps_symm _ (repsOf_spec _ _ hI.1) hΛ hAh))
    (repsOf_of_exists (exists_reps_symm _ (repsOf_spec _ _ hI.2.1) hBh hΛA))
    (repsOf_of_exists (exists_reps_symm _ (repsOf_spec _ _ hI.2.2) hΛ hBh)) 1 hθ hΦ z
end Conc
end GlobalTheory.TwU.KerMove
end
end
section
noncomputable section
namespace GlobalTheory.TwU.KerMove
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Main
open GlobalTheory.TwU TensorProduct
theorem kerTh_move : letI := fun D : D7 => D.host.cmStar; ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → δ ≠ 0 → TaylorLogMetric.IsChi D χ → B.LatAll → B.VecP χ → B.EqP χ → ∀ (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ), 0 < cl → (∀ Q ∈ SS, Formalism.L2.Col.conjPrime₂ Q ∉ SS) → ∀ (a b : ℕ) (N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)) (Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ), TaylorLogMetric.admitted D a b N N' → DatLoc D cc SS cl N N' Ξ → ∀ (e : Matrix (Fin a) (Fin a) D.host.E) (e' : Matrix (Fin b) (Fin b) D.host.E), e * star e = 1 → e' * star e' = 1 → kerTh B χ SS cl (SDLat.smulLat e N) (SDLat.smulLat e' N') (fun x => Ξ (Matrix.toLin' (star e') ∘ₗ x ∘ₗ Matrix.toLin' e)) = TaylorLogMetric.pull D B.tor e e' (kerTh B χ SS cl N N' Ξ) := by
  intro D cc δ B χ hcc hδ hδ0 hχ _ hVec hEq SS cl hcl hSS a b N N' Ξ hA hDat e e' he he'
  exact kernel_theta_move_local SS cl N N' B χ hcc hδ hδ0 hVec hEq hcl hSS Ξ hA hDat e e' he he'
end Main
end GlobalTheory.TwU.KerMove
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
set_option maxHeartbeats 1000000
theorem solution : letI := fun D : D7 => D.host.cmStar; ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → δ ≠ 0 → TaylorLogMetric.IsChi D χ → B.LatAll → B.VecP χ → B.EqP χ → ∀ (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ), 0 < cl → (∀ Q ∈ SS, Formalism.L2.Col.conjPrime₂ Q ∉ SS) → ∀ (a b : ℕ) (N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)) (Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ), TaylorLogMetric.admitted D a b N N' → DatLoc D cc SS cl N N' Ξ → ∀ (e : Matrix (Fin a) (Fin a) D.host.E) (e' : Matrix (Fin b) (Fin b) D.host.E), e * star e = 1 → e' * star e' = 1 → kerTh B χ SS cl (SDLat.smulLat e N) (SDLat.smulLat e' N') (fun x => Ξ (Matrix.toLin' (star e') ∘ₗ x ∘ₗ Matrix.toLin' e)) = TaylorLogMetric.pull D B.tor e e' (kerTh B χ SS cl N N' Ξ) := by
  first | exact @GlobalTheory.TwU.KerMove.kerTh_move | exact GlobalTheory.TwU.KerMove.kerTh_move | (intros; apply GlobalTheory.TwU.KerMove.kerTh_move <;> assumption)
