-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FamGood1.fam_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:44:50.852133+00:00
-- url     : https://prove2.me/submissions/f1948041-3e15-4c89-b328-c583a33b1283

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_d7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFacts
import Theorems.hex_f8.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_sup_stable
import Theorems.hex_90.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_loc_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FamGood1
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable (O : Type) [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω)
  {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
namespace GlobalTheory.CompanionTheory.Ar.FamGood1
theorem _root_.solution {A B : (∀ k, ι k) → AddSubgroup E} (hA : IsLatFamily O x A) (hB : IsLatFamily O x B) :
    IsLatFamily O x fun c => A c ⊔ B c := by
  refine ⟨fun s hs => sup_stable _ (hA.1 s hs) (hB.1 s hs), fun s t hs ht v hv => ?_⟩
  have hf : mseg x s / mseg x t ∈ chartRing O (mseg x) t :=
    ReciprocityTheory.ChartRestriction.G.Geo.div_mem_chartRing (o := O) _ _ _
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hv
  obtain ⟨m, hm⟩ := hA.2 s t hs ht y hy
  obtain ⟨n, hn⟩ := hB.2 s t hs ht z hz
  exact loc_add _ _ (sup_stable _ (hA.1 t ht) (hB.1 t ht)) hf
    ⟨m, AddSubgroup.mem_sup_left hm⟩ ⟨n, AddSubgroup.mem_sup_right hn⟩
end GlobalTheory.CompanionTheory.Ar.FamGood1
