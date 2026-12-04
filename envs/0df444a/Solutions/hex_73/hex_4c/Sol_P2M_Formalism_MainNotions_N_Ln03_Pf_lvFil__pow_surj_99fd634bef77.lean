-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__pow_surj_99fd634bef77
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:56.501868+00:00
-- url     : https://prove2.me/submissions/45ceffd9-7521-40f9-bc6e-59624ed4a1ff

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_64.hex_58.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvFil
import Theorems.hex_9a.hex_87.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__VB_injective_4333b14a71d1
import Theorems.hex_4f.hex_76.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__pow_letter_cd0080a91a68
import Theorems.hex_78.hex_2b.Thm_Formalism_MainNotions_N_Ln03_Pf_lvFil_letter_fin
import Theorems.hex_74.hex_63.Thm_Formalism_MainNotions_N_Ln03_Pf_lvFil_finrank_eq
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    {W : LocWach PD LL O v n} {T : LocLat G Qp LL O} {c : ZMod n}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (hfin : FiniteDimensional LL ↥(Dcris PD T.ρ)) (s : ℕ) (y : T.V ⊗[Qp] B)
    (hy : y ∈ DcrisL PD T.ρ (W.emb c)) :
    ∃ x ∈ DcrisL PD T.ρ (W.emb (c - s)), ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ s) x = y := by
  have h1 := lvFil_letter_fin (W := W) hfin (c - s)
  have h2 := lvFil_letter_fin (W := W) hfin c
  have hmap : ∀ x ∈ DcrisL PD T.ρ (W.emb (c - s)),
      ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ s) x ∈ DcrisL PD T.ρ (W.emb c) := by
    intro x hx
    have := lvFil_φpow_letter (W := W) (T := T) (c - s) s hx
    rwa [sub_add_cancel] at this
  let f := ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ s).restrict hmap
  have hinj : Function.Injective f := by
    intro x x' hxx
    apply Subtype.ext
    have hi : Function.Injective ⇑((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ s) := by
      rw [Module.End.coe_pow]; exact (lvFil_φVB_injective PD).iterate s
    exact hi (congrArg Subtype.val hxx)
  have hrk : Module.finrank LL ↥(DcrisL PD T.ρ (W.emb (c - s))) = Module.finrank LL ↥(DcrisL PD T.ρ (W.emb c)) := by
    have := lvFil_finrank_eq (W := W) hfin (c - s) s
    rw [sub_add_cancel] at this
    exact this.symm
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).mp hinj ⟨y, hy⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩
end Formalism.MainNotions.N.Ln03.Pf
