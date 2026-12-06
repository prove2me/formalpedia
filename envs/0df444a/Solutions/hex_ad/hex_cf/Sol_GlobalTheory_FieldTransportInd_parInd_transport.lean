-- Prove2me | solution 1 for GlobalTheory.FieldTransportInd.parInd_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:57:25.27287+00:00
-- url     : https://prove2.me/submissions/01cd168c-e5e4-462c-a025-c5bf849b4422

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_87.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRingEquivLocalFieldPreservesValuation
import Definitions.hex_c0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubquotientTransport
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_FieldTransportInd_transport_injective
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_FieldTransportInd_deltaHalf_levMap
import Theorems.hex_45.hex_70.Thm_GlobalTheory_FieldTransportInd_leviProj_glEquiv
import Theorems.hex_ec.hex_d6.Thm_GlobalTheory_FieldTransportInd_continuous_glEquiv_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.FieldTransportInd
open GlobalTheory.PRep
open GlobalTheory.SmGL
variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
variable {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  {N : ℕ}
namespace GlobalTheory.FieldTransportInd
theorem _root_.solution (ψ : K ≃+* L) (hψ : Continuous ψ) (e : (Σ a, m a) ≃ Fin N)
    {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Levi K m) W)
    (ρ' : Representation ℂ (Levi L m) W) (hρ : ∀ g, ρ' (levMap ψ g) = ρ g) :
    ∃ T : (parInd e ρ).IntertwiningMap ((parInd e ρ').comp (GlobalTheory.LFun.SplitTie.glEquiv N ψ).toMonoidHom),
      Function.Injective T :=
  ⟨transport _ (continuous_glEquiv_symm ψ hψ) (glEquiv_mem_parab ψ e) (fun p => by
      ext w
      show (deltaHalf L m (GlobalTheory.SmGL.leviProj L e _) : ℂ) • ρ' (GlobalTheory.SmGL.leviProj L e _) w =
        (deltaHalf K m (GlobalTheory.SmGL.leviProj K e p) : ℂ) • ρ (GlobalTheory.SmGL.leviProj K e p) w
      rw [leviProj_glEquiv, deltaHalf_levMap ψ hψ, hρ]),
    transport_injective _ _ _ _⟩
end GlobalTheory.FieldTransportInd
