-- Prove2me | solution 1 for GlobalTheory.CongL.SeedWU2.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:50:23.213239+00:00
-- url     : https://prove2.me/submissions/23e0c888-bc24-46c0-9954-05a2a22726a1

import Mathlib
import Definitions.hex_55.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LatticeDataThicknessBound
import Definitions.hex_0b.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CuspFormLimitTwoPlaces
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong
open GlobalTheory GlobalTheory.CongL
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ}
namespace GlobalTheory.CongL
namespace SeedWU2
theorem _root_.solution {Ty : UnitaryAutomorphicTypeClass} {Gen : ℕ → ℕ → Multiset ℂˣ → Prop} {Wt Wt' : SeedWtU}
    (h : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l : ℕ) [Fact l.Prime] (a : ℕ) (ι : Qbar l ≃+* ℂ)
      (w₀ v' : HeightOneSpectrum (𝓞 E)) (U U' : Submodule ℂ (UA E a → ℂ)), Wt' E l a ι w₀ v' U U' → Wt E l a ι w₀ v' U U')
    (hS : SeedWU2 Ty Gen Wt) : SeedWU2 Ty Gen Wt' := by
  intro E Ω _ _ _ _ _ _ l _ ι a ha d hd T hT U hU w₀ v' hw₀ hs hv' hap S Y
  obtain ⟨Z₀, hZ, hr⟩ := hS E Ω l ι a ha d hd T hT U hU w₀ v' hw₀ hs hv' hap S Y
  exact ⟨Z₀, hZ, fun U' hA hoff hW => hr U' hA hoff (h E l a ι w₀ v' U U' hW)⟩
end SeedWU2
end GlobalTheory.CongL
