-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.finG_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:31:55.55781+00:00
-- url     : https://prove2.me/submissions/fc0fd375-7ae0-40a6-9ee7-a7fa8a462747

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
import Theorems.hex_c8.hex_ec.Thm_UpperTheory_V_Z_Sym_Glob_stab_den
import Theorems.hex_0c.hex_1e.Thm_UpperTheory_V_Z_Sym_Glob_stab_fin_L
import Theorems.hex_c0.hex_5e.Thm_UpperTheory_V_Z_Sym_Glob_stab_norm_le
import Theorems.hex_80.hex_e2.Thm_UpperTheory_V_Z_Sym_Glob_stab_conj_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution [IsTotallyReal F] (hneg : ∀ σ : F →+* ℝ, σ Δ < 0) (ι : U3 Δ →* GA Δ) (hι : IsIotaG ι) (g : GA Δ) :
    {γ : U3 Δ | ∀ v, (g⁻¹ * ι γ * g).1 v ∈ KU (Ov v) (cv v Δ)}.Finite := by
  classical
  have memKU : ∀ (w : Pl F) (y : U3 (cv w Δ)), y ∈ KU (Ov w) (cv w Δ) →
      ∀ i j, IsIntegral (Ov w) ((y : Matrix (Fin 3) (Fin 3) (Lsq (Kv w) (cv w Δ))) i j) := by
    intro w y hy i j
    exact ((show ∀ i j, IsInt (Ov w) ((y : Matrix (Fin 3) (Fin 3) (Lsq (Kv w) (cv w Δ))) i j) ∧
      IsInt (Ov w) (star ((y : Matrix (Fin 3) (Fin 3) (Lsq (Kv w) (cv w Δ))) i j)) from hy) i j).1
  let x : (Fin 3 × Fin 3 × Bool) → ∀ v : Pl F, Lsq (Kv v) (cv v Δ) := fun p v =>
    if p.2.2 then ((g.1 v : U3 (cv v Δ)) : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) (cv v Δ))) p.1 p.2.1
    else (((g.1 v)⁻¹ : U3 (cv v Δ)) : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) (cv v Δ))) p.1 p.2.1
  have hg : ∀ᶠ v in Filter.cofinite, g.1 v ∈ KU (Ov v) (cv v Δ) := g.2
  have hgi : ∀ᶠ v in Filter.cofinite, (g.1 v)⁻¹ ∈ KU (Ov v) (cv v Δ) := (g⁻¹).2
  have hx : ∀ᶠ v in Filter.cofinite, ∀ p, IsIntegral (Ov v) (x p v) := by
    filter_upwards [hg, hgi] with v h1 h2
    rintro ⟨i, j, b⟩
    cases b
    · exact memKU v _ h2 i j
    · exact memKU v _ h1 i j
  obtain ⟨N, hN0, hN⟩ := stab_den x hx
  have hNN : (N * N : 𝓞 F) ≠ 0 := mul_ne_zero hN0 hN0
  have hL := stab_fin_L hneg (N * N) hNN
  have key : ∀ γ ∈ {γ : U3 Δ | ∀ v, (g⁻¹ * ι γ * g).1 v ∈ KU (Ov v) (cv v Δ)}, ∀ i j,
      (γ : Matrix (Fin 3) (Fin 3) (Lsq F Δ)) i j ∈ {x : Lsq F Δ |
        (∀ v : Pl F, IsIntegral (Ov v) (cv v ((N * N : 𝓞 F) : F) • lmap (cv v) Δ x)) ∧
        ∀ σ : F →+* ℝ, σ (x.re ^ 2 - Δ * x.im ^ 2) ≤ 1} := by
    intro γ hγ i j
    refine ⟨fun v => ?_, fun σ => stab_norm_le hneg γ i j σ⟩
    have h1 : ∀ i j, IsIntegral (Ov v)
        (cv v (N : F) • ((g.1 v : U3 (cv v Δ)) : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) (cv v Δ))) i j) :=
      fun i j => hN (i, j, true) v
    have h2 : ∀ i j, IsIntegral (Ov v)
        (cv v (N : F) • (((g.1 v)⁻¹ : U3 (cv v Δ)) : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) (cv v Δ))) i j) :=
      fun i j => hN (i, j, false) v
    have h3 := stab_conj_int (g.1 v) ((ι γ).1 v) h1 h2 (hγ v) i j
    have e1 : (((ι γ).1 v : U3 (cv v Δ)) : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) (cv v Δ))) i j =
        lmap (cv v) Δ ((γ : Matrix (Fin 3) (Fin 3) (Lsq F Δ)) i j) := by
      rw [hι γ v]
      rfl
    have e2 : cv v ((N * N : 𝓞 F) : F) = cv v (N : F) * cv v (N : F) := by
      simp
    rw [e2, ← e1]
    exact h3
  apply Set.Finite.of_finite_image (f := fun γ : U3 Δ => (γ : Matrix (Fin 3) (Fin 3) (Lsq F Δ)))
  · refine (Set.Finite.pi (fun _ : Fin 3 => Set.Finite.pi (fun _ : Fin 3 => hL))).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩
    simp only [Set.mem_pi]
    intro i _ j _
    exact key γ hγ i j
  · intro a _ b _ hab
    exact Subtype.ext hab
end UpperTheory.V.Z.Sym.Glob
