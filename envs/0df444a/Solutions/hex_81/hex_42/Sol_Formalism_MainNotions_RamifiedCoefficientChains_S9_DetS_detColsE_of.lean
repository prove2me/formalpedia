-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS.detColsE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:05:50.495596+00:00
-- url     : https://prove2.me/submissions/f37acc77-2c09-4d83-995b-706f268611d1

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_11.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerUnitAndQFactor
import Theorems.hex_d6.hex_e2.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetS_sigma_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
theorem _root_.solution (hZ : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZTool W) (hA : AdaptBas W) (ha : GMem W) (hb : DetAlg W) :
    DetColsE W := by
  intro d T₁ T₂ F b S η m hS i hi
  obtain ⟨e', m', u, had⟩ := hA d T₁ T₂ F b S η m hS i hi
  set σ := ⌈((1 : ℕ) + (b i + S + η : ℕ) : ℝ) / ((PD.p : ℝ) - 1) + 1⌉₊ with hσ
  have hT : IsCrys PD T₂.ρ := hS.2.2.2.2.2.1.2.1
  obtain ⟨Z, Z', R, hZ0, -, hZk⟩ := hZ hS.1 hS.2.1 1 (b i + S + η) σ
    (Or.inl ⟨rfl, le_rfl, by rw [hσ]⟩) T₂ hT (i - 1) _ e' had.1
  have hZP : ZProps W T₂ i (b i + S + η) σ e' had.1 Z :=
    ⟨hZ0, fun k ζ hζ d' hd' => (hZk k).2 ζ hζ d' hd'⟩
  exact hb d T₁ T₂ F b S η m hS i hi e' m' u had σ Z (sigma_le W hS i) hZ0
    (fun j hmr => ha d T₁ T₂ F b S η m hS i hi e' m' u had σ Z hZP j hmr)
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
