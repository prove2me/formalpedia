-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DisoHm.top_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:19:02.664978+00:00
-- url     : https://prove2.me/submissions/f0531941-5216-4e30-b68d-aadd60ac5db2

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Theorems.hex_68.hex_37.Thm_GlobalTheory_CompanionTheory_DisoHm_inU_top
import Theorems.hex_8f.hex_75.Thm_GlobalTheory_CompanionTheory_DisoHm_scM_bij
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_28.hex_2e.Thm_CrystallineSemistableComparison_P_mapH_bij
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
namespace GlobalTheory.CompanionTheory.DisoHm
theorem _root_.solution (hZ : DH.Zar2) (h : OL l O) (q : X ⟶ Spec (CommRingCat.of O)) (m : ℕ) (𝒱 : Set X.Opens) (hU : sSup 𝒱 = ⊤) (j : ℕ) :
    Function.Bijective ((CH.Mor.restrict (OMm h q m) (St (⊤ : ObjectProperty (Thick (Lm h q m))) 𝒱).ι).pull j) := by
  have hle : St (⊤ : ObjectProperty (Thick (Lm h q m))) 𝒱 ≤ ⊤ := fun _ _ => trivial
  have z := (hZ (Q₀ := ⊤) (Or.inr ⟨(Fact.out : l.Prime).ne_zero, Or.inl rfl⟩) 𝒱 ⊤ hle
    (fun T _ => ⟨trivial, _, rfl, by rw [hU]; exact inU_top T⟩) (fun _ _ _ _ _ => trivial) j).2.2
  have r1 : Function.Bijective ((CH.Mor.restrict (OMm h q m) (⊤ : ObjectProperty (Thick (Lm h q m))).ι).pull j) :=
    CrystallineSemistableComparison.P.mapH_bij _ (GlobalTheory.CompanionTheory.CosieveBC.restrict_bij _ (fun _ => trivial)) j
  have c1 := scM_bij h q m ⊤ j
  have c2 := scM_bij h q m (St (⊤ : ObjectProperty (Thick (Lm h q m))) 𝒱) j
  refine (Function.Bijective.of_comp_iff' c2 _).1 ?_
  have e : ⇑((scM h q m (St (⊤ : ObjectProperty (Thick (Lm h q m))) 𝒱)).pull j) ∘
      ⇑((CH.Mor.restrict (OMm h q m) (St (⊤ : ObjectProperty (Thick (Lm h q m))) 𝒱).ι).pull j) =
      ⇑((incl hle).o.pull j) ∘ ⇑((scM h q m ⊤).pull j) ∘ ⇑((CH.Mor.restrict (OMm h q m) (⊤ : ObjectProperty (Thick (Lm h q m))).ι).pull j) := by
    funext x
    obtain ⟨a, ha, rfl⟩ := CrystallineSemistableComparison.CechClassBoundaries.clsSurj x
    rfl
  rw [e]
  exact z.comp (c1.comp r1)
end GlobalTheory.CompanionTheory.DisoHm
