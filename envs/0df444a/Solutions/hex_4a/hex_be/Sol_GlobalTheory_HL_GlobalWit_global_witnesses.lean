-- Prove2me | solution 1 for GlobalTheory.HL.GlobalWit.global_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:56:51.051391+00:00
-- url     : https://prove2.me/submissions/8776dca3-c051-44fb-bb05-39face1a4f43

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_9c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnesses
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_1a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLatticesStatement
import Definitions.hex_13.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnipotentStatement
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeUniqueTermAlmostAllPlacesStatement
import Definitions.hex_2f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalHermitianFramesRationalWitnessesPhase
import Theorems.hex_86.hex_0a.Thm_GlobalTheory_HL_GlobalWit_th_ne
import Theorems.hex_c4.hex_52.Thm_GlobalTheory_HL_GlobalWit_isTermW_of_close
import Theorems.hex_30.hex_08.Thm_GlobalTheory_HL_GlobalWit_ext_symm
import Theorems.hex_3d.hex_04.Thm_GlobalTheory_HL_GlobalWit_good_places
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e9.hex_59.Thm_GlobalTheory_HL_RatExt_rational_extend
import Theorems.hex_75.hex_76.Thm_GlobalTheory_HL_TermBasic_term_basic
import Theorems.hex_2e.hex_19.Thm_GlobalTheory_HL_WitIndep_th_ne
import Theorems.hex_64.hex_9b.Thm_GlobalTheory_HL_WitIndep_witness_independence
import Theorems.hex_de.hex_7c.Thm_GlobalTheory_T_strong_approximation_unipotent_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


section
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.GlobalWit
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] {L : LocE F E} {r k : ℕ}
variable [IsNonarchimedeanLocalField F] [CharZero F]
end Local
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
private lemma exists_mem_Ext_of_mem_rat (A : Places F E sig) {n : ℕ}
    {K : ∀ p, Subgroup ((Fin n → (A.loc p).Ep) ≃ₗ[(A.loc p).Ep] (Fin n → (A.loc p).Ep))}
    {g : (Fin n → E) ≃ₗ[E] (Fin n → E)} (h : g ∈ A.rat K) (p : HeightOneSpectrum (𝓞 F)) :
    ∃ g' ∈ K p, A.Ext p g g' := h p
end GlobalTheory.HL.GlobalWit
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GlobalWit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
namespace GlobalTheory.HL.GlobalWit
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {sig : E →ₐ[F] E} (A : Places F E sig), ∀ (r k : ℕ) (G : GFrames A r k), 4 * r + 7 ≤ k → ∀ d Λ,
    G.IsTerm d Λ → (∃ n ∈ G.N, ∃ n' ∈ G.N', ∀ p m m', A.Ext p n m → A.Ext p n' m' →
      (G.S p).IsTermW (d p) (A.lat p Λ) m m') ∧
    ∀ m m' : ∀ p, (G.S p).GLV, (∀ p, (G.S p).IsTermW (d p) (A.lat p Λ) (m p) (m' p)) →
      G.om d Λ = ∏ᶠ p, (G.S p).psi (m p) * ((G.S p).psi' (m' p))⁻¹ := by
  intro F E _ _ _ _ _ sig A r k G hk d Λ hT
  have hfin := good_places A r k G hk d Λ hT
  obtain ⟨hL, hloc⟩ := hT
  have key : ∀ p, ∃ q : (G.S p).GLV × (G.S p).GLV, (G.S p).IsTermW (d p) (A.lat p Λ) q.1 q.2 ∧
      ((G.S p).IsTermW (d p) (A.lat p Λ) 1 1 → q = 1) := by
    intro p
    by_cases h : (G.S p).IsTermW (d p) (A.lat p Λ) 1 1
    · exact ⟨1, h, fun _ => rfl⟩
    · haveI := (A.loc p).lf
      haveI := (A.loc p).char0
      exact ⟨(G.S p).wit (d p) (A.lat p Λ),
        (GlobalTheory.HL.TermBasic.term_basic (A.L p) r k (G.S p) (d p) (A.lat p Λ) (hloc p)).2.1,
        fun h' => absurd h' h⟩
  choose q hq using key
  have hmem : ∀ p, (q p).1 ∈ (G.S p).N ∧ (q p).2 ∈ (G.S p).N' := fun p => by
    have h := (hq p).1
    unfold Frames.IsTermW at h
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  have hone : ∀ p, p ∉ {p | ¬ (G.S p).IsTermW (d p) (A.lat p Λ) 1 1} → q p = 1 := fun p hp =>
    (hq p).2 (by simpa using hp)
  have hfinN : {p | ((q p).1)⁻¹ • A.lat p Λ ≠ A.lat p Λ}.Finite := hfin.subset fun p hp => by
    by_contra h
    rw [Set.mem_setOf_eq, hone p h] at hp
    exact hp (by simp)
  have hfinN' : {p | ((q p).2)⁻¹ • A.lat p Λ ≠ A.lat p Λ}.Finite := hfin.subset fun p hp => by
    by_contra h
    rw [Set.mem_setOf_eq, hone p h] at hp
    exact hp (by simp)
  have hcfin : {p | ¬ ∃ u : (𝒪[(A.loc p).Fp])ˣ, ((u : 𝒪[(A.loc p).Fp]) : (A.loc p).Fp) =
      (Units.mk0 (G.S p).th (th_ne (G.S p)) : ((A.loc p).Fp)ˣ)}.Finite := by
    refine G.gg_fin.subset fun p hp => ?_
    by_contra hg
    rw [Set.mem_setOf_eq] at hp hg
    apply hp
    refine ⟨1, ?_⟩
    rw [Units.val_mk0]
    simp [Frames.th, hg]
  obtain ⟨g, hgN, hgP⟩ := (GlobalTheory.T.strong_approximation_unipotent_alt A r k G Λ hL (fun p => Units.mk0 (G.S p).th (th_ne (G.S p)))
    hcfin (fun p => ((q p).1)⁻¹) hfinN).1 (fun p => inv_mem (hmem p).1)
  obtain ⟨g', hg'N, hg'P⟩ := (GlobalTheory.T.strong_approximation_unipotent_alt A r k G Λ hL (fun p => Units.mk0 (G.S p).th (th_ne (G.S p)))
    hcfin (fun p => ((q p).2)⁻¹) hfinN').2 (fun p => inv_mem (hmem p).2)
  refine ⟨⟨g⁻¹, inv_mem hgN, g'⁻¹, inv_mem hg'N, fun p m m' hm hm' => ?_⟩, fun m m' hmm => ?_⟩
  · haveI := (A.loc p).lf
    haveI := (A.loc p).char0
    have hmN : m ∈ (G.S p).N := by
      obtain ⟨m₀, hm₀, hext⟩ := exists_mem_Ext_of_mem_rat A (K := fun p => (G.S p).N) (inv_mem hgN) p
      rwa [((GlobalTheory.HL.RatExt.rational_extend A _ p).2.2.1 g⁻¹).unique hm hext]
    have hm'N : m' ∈ (G.S p).N' := by
      obtain ⟨m₀, hm₀, hext⟩ := exists_mem_Ext_of_mem_rat A (K := fun p => (G.S p).N') (inv_mem hg'N) p
      rwa [((GlobalTheory.HL.RatExt.rational_extend A _ p).2.2.1 g'⁻¹).unique hm' hext]
    refine isTermW_of_close (G.S p) (hq p).1 hmN hm'N (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hxy⟩ := hgP p m.symm (ext_symm A p hm) x hx
      unfold Frames.InTh
      exact ⟨y, hy, hxy⟩
    · obtain ⟨y, hy, hxy⟩ := hg'P p m'.symm (ext_symm A p hm') x hx
      unfold Frames.InTh
      exact ⟨y, hy, hxy⟩
  · unfold GFrames.om
    refine finprod_congr fun p => ?_
    haveI := (A.loc p).lf
    haveI := (A.loc p).char0
    exact (GlobalTheory.HL.WitIndep.witness_independence (A.L p) r k (G.S p) (d p) (A.lat p Λ) (m p) (m' p)
      (hmm p)).1
end GlobalTheory.HL.GlobalWit
