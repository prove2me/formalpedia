-- Prove2me | solution 1 for PositivityTheory.Sph.maxFinT_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:21:11.560058+00:00
-- url     : https://prove2.me/submissions/46857e44-8e77-42fd-8076-1182d0e1b4fc

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_64.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaSubSup
import Theorems.hex_2a.hex_02.Thm_PositivityTheory_Sph_maxAt_of
import Theorems.hex_95.hex_74.Thm_PositivityTheory_Sph_locRep_tri
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {om : Rep σ X W} {v : Pl F}
  {ω : UA σ X.J × UA σ W.J → Module.End ℂ (Fn F n d v)} {ρ : Matrix (Fin n) (Fin d) (AE F E) → Module.End ℂ (Fn F n d v)}
namespace PositivityTheory.Sph
theorem _root_.solution (h : SphTri) : PositivityTheory.HoweDualityUnitaryAlt.MaxFinT := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT v _
  obtain ⟨h1, h2⟩ := h F E σ B a a' G X om om' hT v
  obtain ⟨⟨ω, ρ, L⟩, ⟨ω', ρ', L'⟩⟩ := locRep_tri hT v
  exact ⟨maxAt_of L h1, maxAt_of L' h2⟩
end PositivityTheory.Sph
