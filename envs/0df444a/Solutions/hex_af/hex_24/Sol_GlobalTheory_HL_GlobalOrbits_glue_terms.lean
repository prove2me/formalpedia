-- Prove2me | solution 1 for GlobalTheory.HL.GlobalOrbits.glue_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:41:02.982636+00:00
-- url     : https://prove2.me/submissions/b84e4eaf-2dab-4117-93f5-2f31f8bc6a84

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_1a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLatticesStatement
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueGlobalLatticeOfLocalLatticesStatement
import Definitions.hex_41.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproxStabStatement
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeUniqueTermAlmostAllPlacesStatement
import Definitions.hex_d7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalHermitianFramesTermsOrbitsLocal
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_99.hex_e2.Thm_GlobalTheory_HL_FrameClose_inv_mem
import Theorems.hex_75.hex_76.Thm_GlobalTheory_HL_TermBasic_term_basic
import Theorems.hex_36.hex_3c.Thm_GlobalTheory_T_coordinateLattice_unique_term_almost_all_places
import Theorems.hex_b6.hex_11.Thm_GlobalTheory_T_exists_unique_global_lattice_of_local_lattices
import Theorems.hex_7c.hex_6e.Thm_GlobalTheory_T_numberField_lattice_determined_by_local_lattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GlobalOrbits
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {A : Places F E sig} {r k : ℕ}
namespace GlobalTheory.HL.GlobalOrbits
theorem _root_.solution (G : GFrames A r k) (hk : 4 * r + 7 ≤ k) {d : G.Dat} {Λ₀ : G.Lt}
    (h₀ : G.IsTerm d Λ₀) (Λ : ∀ p, Submodule (A.L p).O (G.S p).V)
    (hΛ : ∀ p, (G.S p).IsTerm (d p) (Λ p)) :
    ∃ Γ, G.IsTerm d Γ ∧ ∀ p, ∃ h ∈ (G.S p).St, A.lat p Γ = h • Λ p := by
  have hstd := GlobalTheory.T.coordinateLattice_unique_term_almost_all_places A r k G hk
  have rec₀ := GlobalTheory.T.numberField_lattice_determined_by_local_lattices A _ Λ₀ h₀.1
  obtain ⟨B, hBfin, hB⟩ : ∃ B : Set (HeightOneSpectrum (𝓞 F)), B.Finite ∧ ∀ p ∉ B,
      A.lat p Λ₀ = Submodule.span (A.L p).O (Set.range fun i => (Pi.single i 1 : (G.S p).V)) ∧
      ∃ h ∈ (G.S p).St, Λ p = h • Submodule.span (A.L p).O (Set.range fun i => (Pi.single i 1 : (G.S p).V)) := by
    refine ⟨_, hstd.union rec₀.2.2, fun p hp => ?_⟩
    haveI := (A.loc p).lf
    haveI := (A.loc p).char0
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hp
    obtain ⟨⟨-, -, -, d₀, hW, -, -, hT1, -, -⟩, hl⟩ := hp
    have hTp : (G.S p).IsTerm (d p) (Submodule.span (A.L p).O (Set.range fun i => (Pi.single i 1 : (G.S p).V))) := by
      rw [← hl]; exact h₀.2 p
    have hd : d₀ = d p :=
      (TermBasic.term_basic _ _ _ _ _ _ hTp).2.2.2.2.2.2.2 d₀ ⟨(1, 1), hW⟩
    refine ⟨hl, hT1 (Λ p) ?_⟩
    rw [hd]; exact hΛ p
  let Λ' : ∀ p, Submodule (A.L p).O (G.S p).V := fun p => if p ∈ B then Λ p else
    Submodule.span (A.L p).O (Set.range fun i => (Pi.single i 1 : (G.S p).V))
  have hterm : ∀ p, (G.S p).IsTerm (d p) (Λ' p) := by
    intro p
    by_cases hp : p ∈ B
    · simp only [Λ', if_pos hp]; exact hΛ p
    · simp only [Λ', if_neg hp]; rw [← (hB p hp).1]; exact h₀.2 p
  have hlat : ∀ p, IsLat (A.L p) (Λ' p) := by
    intro p
    haveI := (A.loc p).lf
    haveI := (A.loc p).char0
    exact (TermBasic.term_basic _ _ _ _ _ _ (hterm p)).1.1
  have hfin : {p | Λ' p ≠ Submodule.span (A.L p).O
      (Set.range fun i => (Pi.single i 1 : Fin (k + 2 * r + 1) → (A.loc p).Ep))}.Finite := by
    refine hBfin.subset fun p hp => ?_
    by_contra hc
    apply hp
    simp only [Λ', if_neg hc]
  obtain ⟨Γ, ⟨hL, hlatΓ⟩, -⟩ := GlobalTheory.T.exists_unique_global_lattice_of_local_lattices A _ Λ' hlat hfin
  refine ⟨Γ, ⟨hL, fun p => (hlatΓ p).symm ▸ hterm p⟩, fun p => ?_⟩
  by_cases hp : p ∈ B
  · refine ⟨1, (G.S p).St.one_mem, ?_⟩
    rw [hlatΓ p, one_smul]
    simp only [Λ', if_pos hp]
  · obtain ⟨h, hh, he⟩ := (hB p hp).2
    refine ⟨h⁻¹, (G.S p).St.inv_mem hh, ?_⟩
    rw [hlatΓ p, he, inv_smul_smul]
    simp only [Λ', if_neg hp]
end GlobalTheory.HL.GlobalOrbits
