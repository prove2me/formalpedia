-- Prove2me | solution 1 for GlobalTheory.T.etaleRealisation_indep_ainfModel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:49.706086+00:00
-- url     : https://prove2.me/submissions/9badbe50-9761-4b16-87b4-1d9860f6321a

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRealisationIndepAinfModel
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRealisationIndepAinfModelStatement
import Theorems.hex_42.hex_37.Thm_GlobalTheory_MemLoc_exists_zeta_eps
import Theorems.hex_13.hex_1c.Thm_GlobalTheory_MemLoc_ker_theta_eq_span_xi
import Theorems.hex_0e.hex_ce.Thm_GlobalTheory_Prism_ModelChange_ofAinf_comp_toAinf
import Theorems.hex_3b.hex_93.Thm_GlobalTheory_Prism_ModelChange_semiBC_comp
import Theorems.hex_2b.hex_94.Thm_GlobalTheory_Prism_ModelChange_toAinf_comp_ofAinf
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_Prism_Realises_of_generator
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_Prism_exists_isFrac
import Theorems.hex_59.hex_ae.Thm_GlobalTheory_Prism_isUnit_inclW_of_span
import Theorems.hex_bc.hex_ba.Thm_GlobalTheory_Prism_smul_eq_of_isUnit
import Theorems.hex_86.hex_b4.Thm_P2M_GlobalTheory_Prism_Hom_ext__fc72cc082215
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
namespace IsAinf
variable {K : FinExt l} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
end IsAinf
end GlobalTheory.Prism
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
variable (l)
end GlobalTheory.Prism
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
namespace IsAinf
variable {K : FinExt l} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
theorem exists_generator (H : IsAinf K P e) : ∃ d : ↥P.I, Ideal.span {(d : P.A)} = P.I ∧ (d : P.A) ≠ 0 := by
  obtain ⟨ξ, h, h0, -⟩ := Prism.exists_generator l
  obtain ⟨d, rfl⟩ := e.surjective ξ
  have key : ∀ a, a ∈ Ideal.span {d} ↔ a ∈ P.I := fun a => by
    rw [H.e_I, ← RingHom.mem_ker, h, Ideal.mem_span_singleton, Ideal.mem_span_singleton, map_dvd_iff]
  exact ⟨⟨d, (key d).1 (Ideal.mem_span_singleton_self d)⟩, Ideal.ext key,
    fun h1 => h0 (by rw [show d = 0 from h1, map_zero])⟩
end IsAinf
end GlobalTheory.Prism
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
namespace IsAinf
variable {K : FinExt l} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
theorem map_I (H : IsAinf K P e) : P.I.map e = RingHom.ker (Per.θ l) := by
  ext a
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [Ideal.apply_mem_of_equiv_iff, H.e_I, RingHom.mem_ker]
end IsAinf
end GlobalTheory.Prism
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
namespace IsAinf
variable {K : FinExt l} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
theorem isUnit_inclW (H : IsAinf K P e) {d : P.A} (hd : Ideal.span {d} = P.I) : IsUnit (inclW l (e d)) :=
  isUnit_inclW_of_span (by rw [← H.map_I, ← hd, Ideal.map_span, Set.image_singleton])
end IsAinf
end GlobalTheory.Prism
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.Prism.ModelChange
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
variable {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
theorem realises_of {M : FCrys l ↥(OL K)} {P P' : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
    {e' : P'.A ≃+* Ainf l} {ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)} (H : IsAinf K P e) (c : Hom P P')
    (hc : ∀ a, e' (c.f a) = e a) {j' : M.M P' →ₛₗ[(inclW l).comp e'.toRingHom] (WCb l ⊗[ℤ_[l]] T)}
    (hj : Realises K M P' e' T ρ j') : Realises K M P e T ρ (jOfModel c hc j') := by
  have H' := hj.ainf
  obtain ⟨d₀, hd, hd0⟩ := H.exists_generator
  refine Realises.of_generator H ?_ d₀ hd ?_ ?_
  · exact semiBC_comp (f := c.f) (g := (inclW l).comp e'.toRingHom) (h := (inclW l).comp e.toRingHom)
      (u := M.tr c) (v := j') (w := jOfModel c hc j') (fun a => congrArg (inclW l) (hc a)) (fun _ => rfl)
      (M.tr_bc c) hj.bc
  · intro x m k h
    have : IsDomain P'.A := e'.toMulEquiv.isDomain
    have := M.proj P'
    let d' : ↥P'.I := ⟨c.f d₀, c.f_I _ d₀.2⟩
    have hd'e : e' (d' : P'.A) = e d₀ := hc _
    have hd'0 : (d' : P'.A) ≠ 0 := fun h0 => hd0 (e.injective (by rw [← hd'e, h0, map_zero, map_zero]))
    obtain ⟨n, i, hn⟩ := exists_isFrac (d' : P'.A) (M.Φ P' d' (M.tr c x))
    obtain ⟨r, hr⟩ := M.Φ_nat c d₀ d' x m k n i h hn
    have heq : (d' : P'.A) ^ i • M.tr c m = (d' : P'.A) ^ k • n :=
      sub_eq_zero.1 ((smul_eq_zero.1 hr).resolve_left (pow_ne_zero _ (mul_ne_zero hd'0 hd'0)))
    have hu : IsUnit (((inclW l).comp e'.toRingHom) (d' : P'.A)) := by
      change IsUnit (inclW l (e' (d' : P'.A))); rw [hd'e]; exact H.isUnit_inclW hd
    have key := smul_eq_of_isUnit j' hu heq (hj.j_φ d' hd'0 (M.tr c x) n i hn)
    change inclW l (e d₀) ^ k • _ = j' (M.tr c m)
    rw [← hd'e]; exact key
  · intro g x
    have hcg : c.comp (H.galHom g) = (H'.galHom g).comp c := Hom.ext' (RingHom.ext fun a => e'.injective (by
      change e' (c.f ((H.galHom g).f a)) = e' ((H'.galHom g).f (c.f a))
      rw [hc, H.e_galHom, H'.e_galHom, hc]))
    have e0 : M.tr c (M.tr (H.galHom g) x) = M.tr (H'.galHom g) (M.tr c x) :=
      (M.tr_comp _ _ x).symm.trans ((congrArg (fun f => M.tr f x) hcg).trans (M.tr_comp _ _ x))
    exact (congrArg j' e0).trans (hj.j_act g (M.tr c x))
end GlobalTheory.Prism.ModelChange
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
end GlobalTheory.Prism
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory.Prism.ModelChange
theorem GlobalTheory.Prism.realisation_indep_model : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (P₀ : Obj l ↥(OL K)) (e₀ : P₀.A ≃+* Ainf l), IsAinf K P₀ e₀ → ∃ a : Hom P₀ (ainfObj K), ∀ (M : FCrys l ↥(OL K)), Function.Bijective (M.tr a) ∧ ∀ (T : Type) [AddCommGroup T] [Module ℤ_[l] T] (ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)), (∀ j₀ : M.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T), Realises K M (ainfObj K) (ainfId K) T ρ j₀ → ∃ j : M.M P₀ →ₛₗ[(inclW l).comp e₀.toRingHom] (WCb l ⊗[ℤ_[l]] T), Realises K M P₀ e₀ T ρ j) ∧ (∀ j : M.M P₀ →ₛₗ[(inclW l).comp e₀.toRingHom] (WCb l ⊗[ℤ_[l]] T), Realises K M P₀ e₀ T ρ j → ∃ j₀ : M.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T), Realises K M (ainfObj K) (ainfId K) T ρ j₀ ∧ ∀ x, j₀ (M.tr a x) = j x) := by
  intro l _ K P₀ e₀ H
  refine ⟨toAinf H, fun M => ⟨?_, fun T _ _ ρ => ⟨fun j₀ hj₀ => ⟨_, realises_of H (toAinf H) (fun _ => rfl) hj₀⟩,
    fun j hj => ⟨_, realises_of (isAinf_ainfObj K) (ofAinf H) (fun a => by exact e₀.apply_symm_apply a) hj,
      fun x => ?_⟩⟩⟩⟩
  · refine Function.bijective_iff_has_inverse.2 ⟨M.tr (ofAinf H), fun x => ?_, fun y => ?_⟩
    · rw [← M.tr_comp, ofAinf_comp_toAinf, M.tr_id]
    · rw [← M.tr_comp, toAinf_comp_ofAinf, M.tr_id]
  · change j (M.tr (ofAinf H) (M.tr (toAinf H) x)) = j x
    rw [← M.tr_comp, ofAinf_comp_toAinf, M.tr_id]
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (P₀ : Obj l ↥(OL K)) (e₀ : P₀.A ≃+* Ainf l), IsAinf K P₀ e₀ → ∃ a : Hom P₀ (ainfObj K), ∀ (M : FCrys l ↥(OL K)), Function.Bijective (M.tr a) ∧ ∀ (T : Type) [AddCommGroup T] [Module ℤ_[l] T] (ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)), (∀ j₀ : M.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T), Realises K M (ainfObj K) (ainfId K) T ρ j₀ → ∃ j : M.M P₀ →ₛₗ[(inclW l).comp e₀.toRingHom] (WCb l ⊗[ℤ_[l]] T), Realises K M P₀ e₀ T ρ j) ∧ (∀ j : M.M P₀ →ₛₗ[(inclW l).comp e₀.toRingHom] (WCb l ⊗[ℤ_[l]] T), Realises K M P₀ e₀ T ρ j → ∃ j₀ : M.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T), Realises K M (ainfObj K) (ainfId K) T ρ j₀ ∧ ∀ x, j₀ (M.tr a x) = j x) := by
  first | exact @GlobalTheory.Prism.realisation_indep_model | exact GlobalTheory.Prism.realisation_indep_model | (intros; apply GlobalTheory.Prism.realisation_indep_model <;> assumption)
