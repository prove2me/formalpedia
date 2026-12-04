-- Prove2me | solution 1 for GlobalTheory.FunObj.eq_one_of_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:19:36.671506+00:00
-- url     : https://prove2.me/submissions/68dba46f-aa52-413e-b96b-97d68d5d1e0d

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Theorems.hex_df.hex_3d.Thm_GlobalTheory_FunObj_cong_of_conj_mem
import Theorems.hex_dd.hex_76.Thm_GlobalTheory_FunObj_eq_one_of_conj_mem_of_pow
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_31.hex_63.Thm_Formalism_L2_G_sig_conj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_3e.Thm_Formalism_UG_Final_StabFinite
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG
open GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable [StarRing E] {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {Λ : Submodule (𝓞 E) (Fin n → E)} {𝔪 : Ideal (𝓞 E)}
namespace GlobalTheory.FunObj
theorem _root_.solution (hH : IsHerm (hc.sig : E →+* E) J) (hd : IsUnit J.det) (hdef : IsTotDef hc.sig J)
    (hΛ : Submodule.IsLattice E Λ) (h𝔪 : 𝔪 ≠ ⊥) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (w w' : HeightOneSpectrum (𝓞 E)) (hw : 𝔪 ≤ w.asIdeal) (hw' : 𝔪 ≤ w'.asIdeal) (hpw : (p : 𝓞 E) ∈ w.asIdeal)
    (hqw : (q : 𝓞 E) ∈ w'.asIdeal) {g : GL (Fin n) 𝒜} {γ : GL (Fin n) E} (hγ : γ ∈ UR hc J)
    (h : g⁻¹ * bc ιA γ * g ∈ congLev hc J Λ 𝔪) : γ = 1 := by
  have hL := P.global_lattice_isLattice_holds F E (Fin n) Λ (Module.Finite.iff_fg.2 hΛ.fg) hΛ.span_eq_top g
  have hfin := Formalism.UG.Final.StabFinite F E (Fin n) hc.sig J (Formalism.L2.G.sig_conj hc) hH hd hdef _
    (Module.Finite.iff_fg.2 hL.fg) hL.span_eq_top
  obtain ⟨N, hN, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite
    (⟨γ, hγ, (cong_of_conj_mem hΛ h𝔪 h).1⟩ : level (hc.sig : E →+* E) J (CS.globLat g Λ)))
  have h2 : γ ^ N = 1 := congrArg Subtype.val h1
  have cop : ∀ (u : HeightOneSpectrum (𝓞 E)) (a b : ℕ), a.Coprime b → (a : 𝓞 E) ∈ u.asIdeal → (b : 𝓞 E) ∉ u.asIdeal := by
    intro u a b hab ha hb
    obtain ⟨s, t, e⟩ : IsCoprime (a : 𝓞 E) (b : 𝓞 E) := hab.cast
    exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (e ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)))
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p hp.ne_one
  have h3 : g⁻¹ * bc ιA (γ ^ p ^ a) * g ∈ congLev hc J Λ 𝔪 := by
    have := Subgroup.pow_mem _ h (p ^ a)
    have e := conj_pow (i := p ^ a) (a := g⁻¹) (b := bc ιA γ)
    rw [inv_inv] at e
    rwa [e, ← map_pow] at this
  have h4 := eq_one_of_conj_mem_of_pow hΛ h𝔪 h3 w hw (cop w p m (hp.coprime_iff_not_dvd.2 hm) hpw) (by rw [← pow_mul, h2])
  exact eq_one_of_conj_mem_of_pow hΛ h𝔪 h w' hw'
    (cop w' q _ (((Nat.coprime_primes hq hp).2 hpq.symm).pow_right a) hqw) h4
end GlobalTheory.FunObj
