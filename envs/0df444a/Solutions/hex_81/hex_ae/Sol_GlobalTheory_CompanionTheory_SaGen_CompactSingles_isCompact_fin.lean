-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.CompactSingles.isCompact_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:55:41.070422+00:00
-- url     : https://prove2.me/submissions/24cb668d-8e11-46bc-a05b-2a50cbf090f6

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_47.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSpecialUnitarySupport
import Theorems.hex_96.hex_2c.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_idem_self
import Theorems.hex_37.hex_36.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_idem_orth
import Theorems.hex_4a.hex_1c.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_idem_add
import Theorems.hex_5f.hex_8d.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_idem_empty
import Theorems.hex_3f.hex_dd.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_SUSupp_zero_eq
import Theorems.hex_f7.hex_4d.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_isCompact_add
import Theorems.hex_c3.hex_5e.Thm_GlobalTheory_Published_StrongApprox_exists_isPlacesIdem
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.CompactSingles
open GlobalTheory.CompanionTheory.StrongApproxSub GlobalTheory.CompanionTheory.Sa2Prod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
namespace GlobalTheory.CompanionTheory.SaGen.CompactSingles
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (T₂ : Finset (HeightOneSpectrum (𝓞 F))) :
    ∀ {δ : AF F}, IsPlacesIdem (∅ : Finset (InfinitePlace F)) T₂ δ →
      (∀ v ∈ T₂, ∀ e : AF F, IsPlacesIdem ∅ {v} e → IsCompact (SUSupp σ J e)) → IsCompact (SUSupp σ J δ) := by
  classical
  induction T₂ using Finset.induction_on with
  | empty =>
    intro δ hδ _
    rw [idem_empty hδ, SUSupp_zero_eq]
    exact isCompact_singleton
  | insert v T hv ih =>
    intro δ hδ hc
    obtain ⟨e, he⟩ := StrongApprox.exists_isPlacesIdem (F := F) ∅ {v}
    obtain ⟨d, hd⟩ := StrongApprox.exists_isPlacesIdem (F := F) ∅ T
    have h₁ : Disjoint (∅ : Finset (InfinitePlace F)) ∅ := Finset.disjoint_empty_left _
    have h₂ : Disjoint ({v} : Finset (HeightOneSpectrum (𝓞 F))) T := Finset.disjoint_singleton_left.2 hv
    have hδ' : IsPlacesIdem ((∅ : Finset (InfinitePlace F)) ∪ ∅) ({v} ∪ T) δ := by
      rwa [Finset.empty_union, ← Finset.insert_eq]
    rw [idem_add he hd h₁ h₂ hδ']
    exact isCompact_add (idem_self he) (idem_self hd) (idem_orth he hd h₁ h₂)
      (hc v (Finset.mem_insert_self v T) e he) (ih hd fun u hu => hc u (Finset.mem_insert_of_mem hu))
end GlobalTheory.CompanionTheory.SaGen.CompactSingles
