-- Prove2me | solution 1 for GlobalTheory.LevScalar.isIntegral_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:00:49.664489+00:00
-- url     : https://prove2.me/submissions/9dbd8cf4-1cf9-462d-8024-bee988ff0fb9

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_96.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelComponentsDoubleCosetsCongruenceStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverComparisonScalarEqOne
import Theorems.hex_3c.hex_06.Thm_GlobalTheory_LevScalar_isIntegral_eig_of_congr
import Theorems.hex_c2.hex_d0.Thm_GlobalTheory_LevScalar_det_ne_zero_of_gram
import Theorems.hex_f4.hex_1e.Thm_GlobalTheory_LevScalar_row_eig_conj
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_47.hex_ec.Thm_GlobalTheory_T_principalLevel_components_doubleCosets_congruence


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
open GlobalTheory GlobalTheory.LevScalar
open scoped Matrix
namespace GlobalTheory.LevScalar
theorem _root_.solution {D : D7} {j : ℕ} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
    {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r}
    {dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r} (hL : Laws D j Xo c U dict)
    {σ : c.F →+* ℂ} (hσ : GoodEmb c σ) (k : (U σ).Comp) {γ : GL (Fin D.R.r) D.host.E} (hγ : γ ∈ ((U σ).X k).Γ)
    {τ : D.host.E →+* ℂ} (hτ : τ ∈ ((U σ).X k).Ψ) (lam : ℂ) (w : Fin D.R.r → ℂ) (hw : w ≠ 0)
    (he : w ᵥ* (γ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E).map τ = lam • w) :
    IsIntegral ℤ ((lam - 1) / l.M) := by
  obtain ⟨G, Λ, g, Λk, u, -, hk, -⟩ := GlobalTheory.T.principalLevel_components_doubleCosets_congruence D j H Dw l Xo c U dict hL σ hσ
  obtain ⟨hG, -, -, hfg, hsp, hu, hΓ, -⟩ := hk k
  obtain ⟨γ', ⟨-, hc⟩, hint⟩ := hΓ γ hγ
  have hdet := det_ne_zero_of_gram τ G (hG ▸ ((U σ).X k).Gm_det) _ (hu τ hτ)
  obtain ⟨w', hw', he'⟩ := row_eig_conj _ _ _ hdet (hint τ hτ) lam w hw he
  have h3 := l.three_le
  exact isIntegral_eig_of_congr _ hfg hsp l.M (by omega) _ hc τ w' hw' lam he'
end GlobalTheory.LevScalar
