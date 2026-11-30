-- Prove2me | solution 1 for PI.OmLocU.UnN.unit_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:36:41.665364+00:00
-- url     : https://prove2.me/submissions/4a82658e-d1de-4a27-bc5f-70bfc0767d0e

import Mathlib
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
import Definitions.hex_5c.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitOfPair
import Theorems.hex_ca.hex_02.Thm_PI_OmLocU_UnN_isU_neg
import Theorems.hex_7b.hex_40.Thm_PI_OmLocU_UnN_isU_of_mul
import Theorems.hex_15.hex_99.Thm_P2M_PI_OmLocU_UnN_hR_add_left__cde3d7157e59
import Theorems.hex_29.hex_ad.Thm_P2M_PI_OmLocU_UnN_hR_add_right__992c985833d9
import Theorems.hex_c0.hex_1e.Thm_PI_OmLocU_Orb_hR_conj
import Theorems.hex_28.hex_6a.Thm_PI_OmLocU_Orb_hR_smul_right
import Theorems.hex_b5.hex_d0.Thm_PI_OmLocU_Orb_oSmul
import Theorems.hex_06.hex_a6.Thm_PI_OmLocU_Orb_oSub
import Theorems.hex_ec.hex_ce.Thm_PI_OmLocU_Orb_sigR_invol
import Theorems.hex_04.hex_fe.Thm_PI_OmLocU_UnN_sigR_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.UnN
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG PI.OmLocU.Orb PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.UnN
theorem _root_.solution (hF : FixLoc σ v) (hstd : StdHyp σ J ψ)
    (hL : ∃ L : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L ∧ (L : Set (Fin n → E)) = Λ)
    (hsd : IsSDLoc σ J v Λ) {ι : Type} (X : ι → Fin n → Fv F v ⊗[F] E)
    (p q : Fin n → Fv F v ⊗[F] E) (hp : p ∈ PerpG σ J v Λ X) (hq : q ∈ PerpG σ J v Λ X)
    (t : Fv F v ⊗[F] E) (ht : t ∈ OEv (E := E) v)
    (hu : IsU v (t * hR (Fv F v) σ J q p + sigR (Fv F v) σ (t * hR (Fv F v) σ J q p))) :
    ∃ r ∈ PerpG σ J v Λ X, IsU v (hR (Fv F v) σ J r r) := by
  have hcm := hstd.1
  have hJ := hstd.2.1.1
  set s := sigR (Fv F v) σ t with hs
  have hs0 : s ∈ OEv (E := E) v := sigR_mem σ v ht
  have hss : sigR (Fv F v) σ s = t := sigR_invol σ v hcm t
  set r := p + s • q with hr
  have hrP : r ∈ PerpG σ J v Λ X := by
    refine ⟨Submodule.add_mem _ hp.1 (oSmul v Λ hL s hs0 q hq.1), fun i => ?_⟩
    rw [hr, hR_add_right', hR_smul_right, hp.2 i, hq.2 i, mul_zero, add_zero]
  set α := hR (Fv F v) σ J p p
  set β := hR (Fv F v) σ J q q
  set c := hR (Fv F v) σ J q p
  have hpq : hR (Fv F v) σ J p q = sigR (Fv F v) σ c := (hR_conj σ J v hcm hJ q p).symm
  have hrr : hR (Fv F v) σ J r r = (t * c + sigR (Fv F v) σ (t * c)) + (α + t * s * β) := by
    rw [hr, hR_add_left', hR_add_right', hR_add_right', hR_smul_left, hR_smul_left, hR_smul_right,
      hR_smul_right, hpq, hss, map_mul]
    rw [hs]; ring
  have hα0 : α ∈ OEv (E := E) v := (hsd p).1 hp.1 p hp.1
  have hβ0 : β ∈ OEv (E := E) v := (hsd q).1 hq.1 q hq.1
  have hr0 : hR (Fv F v) σ J r r ∈ OEv (E := E) v := (hsd r).1 hrP.1 r hrP.1
  have hαf : sigR (Fv F v) σ α = α := hR_conj σ J v hcm hJ p p
  have hβf : sigR (Fv F v) σ β = β := hR_conj σ J v hcm hJ q q
  have hrf : sigR (Fv F v) σ (hR (Fv F v) σ J r r) = hR (Fv F v) σ J r r := hR_conj σ J v hcm hJ r r
  have hts0 : t * s ∈ OEv (E := E) v := (oSub v).2 _ ht _ hs0
  have htsβ0 : t * s * β ∈ OEv (E := E) v := (oSub v).2 _ hts0 _ hβ0
  have htsβf : sigR (Fv F v) σ (t * s * β) = t * s * β := by
    rw [map_mul, map_mul, hss, hβf, hs]; ring
  have hm0 : -(α + t * s * β) ∈ OEv (E := E) v := oev_neg v (oev_add v hα0 htsβ0)
  have hmf : sigR (Fv F v) σ (-(α + t * s * β)) = -(α + t * s * β) := by
    rw [map_neg, map_add, hαf, htsβf]
  have hsum : hR (Fv F v) σ J r r + -(α + t * s * β) = t * c + sigR (Fv F v) σ (t * c) := by
    rw [hrr]; ring
  rcases hF hcm _ hr0 _ hm0 hrf hmf (by rw [hsum]; exact hu) with h | h
  · exact ⟨r, hrP, h⟩
  · have h' : IsU v (-α + -(t * s * β)) := by rw [← neg_add]; exact h
    rcases hF hcm _ (oev_neg v hα0) _ (oev_neg v htsβ0) (by rw [map_neg, hαf]) (by rw [map_neg, htsβf]) h'
      with h2 | h2
    · exact ⟨p, hp, isU_neg v h2⟩
    · exact ⟨q, hq, isU_of_mul v hts0 (isU_neg v h2)⟩
end PI.OmLocU.UnN
