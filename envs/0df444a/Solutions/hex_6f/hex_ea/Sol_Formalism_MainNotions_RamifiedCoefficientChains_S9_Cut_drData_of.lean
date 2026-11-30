-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.drData_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:05.4448+00:00
-- url     : https://prove2.me/submissions/3961ae96-fba3-4744-a082-c6fe25819e67

import Mathlib
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_c2.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkDcrisLSumZero
import Definitions.hex_06.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachQuotientCyclicDecomposition
import Theorems.hex_47.hex_a3.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Cut_qR_nil_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
theorem _root_.solution (hπ : W.π₀ ∈ W.AΔ) (h1 : DRFree W) (h2 : DRQEta W) (h3 : DRLat W hπ) :
    ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
      SetCS W d T₁ T₂ F b S η m → ∀ i ∈ evens n d,
        DRData W T₂ hπ i (b i + S) m (2 * ⌊cD PD.p (hpar n b S + η)⌋₊) (finrank LL T₂.V * S) := by
  intro d T₁ T₂ F b S η m hS i hi
  obtain ⟨hfree, hfin⟩ := h1 d T₁ T₂ F b S η m hS i hi
  obtain ⟨m', hm', g, k, he, htor, hrk⟩ := h3 d T₁ T₂ F b S η m hS i hi
  unfold DRData
  exact ⟨m', hm', g, k, hfree, hfin,
    qR_nil_of W hπ T₂ i (b i + S) η (h2 d T₁ T₂ F b S η m hS i hi), he, htor, hrk⟩
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
