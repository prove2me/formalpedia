-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.u3upPf_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:07:47.74518+00:00
-- url     : https://prove2.me/submissions/2f132340-2480-4e2b-820e-9eda6e160aee

import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_2d.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_NinLamPf
import Definitions.hex_4e.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GamPiPf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Theorems.hex_a5.hex_1d.Thm_Formalism_MainNotions_N_Ln34_u3upPf_PiNS_one
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_9d.hex_d6.Thm_Formalism_MainNotions_N_Ln34_PiNS_le_N
import Theorems.hex_e6.hex_9c.Thm_Formalism_MainNotions_N_Ln34_mem_InvS
import Theorems.hex_42.hex_65.Thm_Formalism_MainNotions_N_Ln34_mem_LamPS
import Theorems.hex_84.hex_37.Thm_Formalism_MainNotions_N_Ln34_mem_NcS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (π' Eπ : LetA O n) (h' M ρ : ℕ) (c : ZMod n)
    (α : FrA W π' Eπ h' M c) (β : FrB W π' Eπ h' M c)
    (hMF : ModelF W T₂ Pt π' Eπ h' M c α β) (hM : 1 ≤ M) (hW : WKill W F ρ)
    (hNL : NinLam W T₁ Eπ h') (hG1 : GamPi W T₁ π') (hG2 : GamPi W T₂ π')
    (x : LA W T₂ π' c) (hx : x ∈ LamLA W T₂ π' Eπ h' c ⊤) (hxN : x ∈ NL W T₂ Pt π' Eπ h' c)
    (y : W.DD T₂) (hy : y ∈ LamPS W T₂ Eπ h' c)
    (hα : α T₂ ⟨x, hx⟩ = mkP W T₂ π' Eπ h' M c y hy) : LiftsBy W F π' Eπ h' ρ c y := by
  obtain ⟨n₂, hn₂, hn₂N, hα₂⟩ := hMF.1 x hx hxN
  have hd : y - n₂ ∈ PiNS W T₂ π' M := by
    refine (hMF.2.2.1 M hM le_rfl).1 0 (Submodule.zero_mem _) (y - n₂)
      (Submodule.sub_mem _ hy hn₂) ?_ (Submodule.zero_mem _)
    have h0 : (⟨0, Submodule.zero_mem _⟩ : ↥(LamLA W T₂ π' Eπ h' c ⊤)) = 0 := rfl
    rw [h0, map_zero]
    symm
    show Submodule.Quotient.mk ((⟨y, hy⟩ : ↥(LamPS W T₂ Eπ h' c)) - ⟨n₂, hn₂⟩) =
      (0 : QLamP W T₂ π' Eπ h' M c)
    rw [Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hα.symm.trans hα₂
  have hyN : y ∈ NcS W T₂ c := by
    obtain ⟨-, hΔ, hl⟩ := (mem_LamPS W T₂ Eπ h' c y).1 hy
    refine (mem_NcS W T₂ c y).2 ⟨?_, hΔ, hl⟩
    have h1 := PiNS_le_N W T₂ π' M hd
    have h2 := ((mem_NcS W T₂ c n₂).1 hn₂N).1
    have h3 := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at h3
  obtain ⟨n₁, hn₁, hF⟩ := hW c n₂ hn₂N
  refine ⟨(mem_InvS W T₂ π' Eπ h' 1 c y).2 ⟨hy, (Submodule.mem_inf.1 (hG2 c y hyN)).1⟩, n₁,
    (mem_InvS W T₁ π' Eπ h' 1 c n₁).2 ⟨hNL c hn₁, (Submodule.mem_inf.1 (hG1 c n₁ hn₁)).1⟩, ?_⟩
  rw [hF, ← smul_sub]
  exact Submodule.smul_mem _ _ (u3upPf_PiNS_one W T₂ π' hM hd)
end Formalism.MainNotions.N.Ln34
