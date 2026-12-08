-- Prove2me | solution 1 for Formalism.L2.Col.invAt_of_adForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:07:23.331076+00:00
-- url     : https://prove2.me/submissions/76534677-798f-40da-9f36-8b1227334bfd

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_c1.hex_51.Thm_Formalism_L2_Col_vfi_ufGL_ratHom
import Theorems.hex_2c.hex_f7.Thm_Formalism_L2_Col_vfi_typ
import Theorems.hex_56.hex_0c.Thm_Formalism_L2_Col_vfi_isTr_frMul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_2c.hex_b6.Thm_Formalism_L2_Col_rlc_rel_of_orbit
import Theorems.hex_da.hex_d6.Thm_Formalism_L2_Col_span_evV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {n : ℕ} [NeZero n] {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (hc : CMData X.F X.E) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (lam : X.Tau → DomWeight n) (Lf : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
  (c₀ : DiaG X.E ST) {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 X.F))}
  (L : StepLevel X.F X.E hc.sig (1 : Matrix (Fin n) (Fin n) X.E) T f bad)
variable {L}
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n ST SG) (hL : IsLevOf hc σ₀ Λ L (ST := ST))
    (g : UPts hc.sig (1 : Matrix (Fin n) (Fin n) X.E) (FiniteAdeleRing (𝓞 X.F) X.F) → FrS X σ₀ n → ℂ)
    (hg : g ∈ AdForms L (embAt σ₀ X.emb) lam) :
    (roundEv σ₀ hσ lam Lf Λ).InvAt
      (fun c => g (ptOfD hc n ST SG c₀ ((formGSD (roundPk X lam Lf) Λ).outSec.rep c))) := by
  intro c
  refine ⟨?_, fun a ha => ?_⟩
  · have h1 := hg.2 (ptOfD hc n ST SG c₀ ((formGSD (roundPk X lam Lf) Λ).outSec.rep c)) trivial
    rw [← span_evV X.emb 1 lam σ₀] at h1
    exact h1
  · set yc : UAd hc n := ptOfD hc n ST SG c₀ ((formGSD (roundPk X lam Lf) Λ).outSec.rep c) with hyc
    have h0 : decoOfD n ST SG c₀ (yc : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) =
        (formGSD (roundPk X lam Lf) Λ).outSec.rep c := decoOfD_ptOfD hc n ST SG hS c₀ _
    have h1 : decoOf ST SG (yc : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) =
        (a : UF X.E n × Λ.grp) • decoOf ST SG (yc : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) := by
      apply rla_dia_inj n ST SG c₀
      show decoOfD n ST SG c₀ (yc : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) =
        (a : UF X.E n × Λ.grp) • decoOfD n ST SG c₀ (yc : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F))
      rw [h0]
      exact (MulAction.mem_stabilizer_iff.1 ha).symm
    obtain ⟨γ, k, hγ, hk, e⟩ := rlc_rel_of_orbit hc n ST SG Λ.grp a h1
    funext z
    show σ₀ ((Λ.chr a.2 : X.Kˣ) : X.K) • g yc (frMul σ₀ (ufGL X.E n a.1)⁻¹ z) = g yc z
    have hk' : ((k⁻¹ : levU hc n ST SG Λ.grp) : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) ∈ L.U := by
      rw [hL.U_eq]; exact (k⁻¹).2
    have h2 := hg.1 γ.1 γ.2 yc yc ⟨_, hk'⟩ (by rw [Subgroup.coe_inv]; exact e) z (frMul σ₀ (γ : GL (Fin n) X.E)⁻¹ z)
      (vfi_isTr_frMul σ₀ γ.1 z)
    rw [h2, hL.chi_eq _ (k⁻¹).2, vfi_typ, inv_inv, hk, ← hγ, vfi_ufGL_ratHom]
    rfl
end Formalism.L2.Col
