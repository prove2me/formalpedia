-- Prove2me | solution 1 for period_ring_base.base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:23:55.143481+00:00
-- url     : https://prove2.me/submissions/849d7936-2083-4272-9afe-511cb5f23da0

import Definitions.hex_44.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_GaloisPeriodCyclotomic
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
import Definitions.hex_39.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_BaseAinfPlus
import Definitions.hex_da.hex_f7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_BasedP
import Definitions.hex_47.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_BaseFixed
import Definitions.hex_0b.hex_24.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_Base
import Theorems.hex_8f.hex_37.Thm_P2M_FrobeniusComplexOne_Bridge_RingBasics__C_one_6ba192f7a3c9
import Theorems.hex_d5.hex_ed.Thm_P2M_FrobeniusMulComplex_Bridge_RingBasics__C_mul_4ba57f474127
import Theorems.hex_14.hex_9f.Thm_P2M_GlobalTheory_MemLoc_ActLaws__D_mul_195d54456f5d
import Theorems.hex_bf.hex_64.Thm_P2M_GlobalTheory_MemLoc_ActLaws__D_one_416dd4935f86
import Theorems.hex_7b.hex_e4.Thm_P2M_GlobalTheory_RingBasics__C_mul_9367b373af8b
import Theorems.hex_e7.hex_d1.Thm_P2M_GlobalTheory_RingBasics__C_one_5c042d22c20c
import Theorems.hex_b5.hex_d2.Thm_P2M_PositivityTheory_LocInh__D_mul_f823db46030e
import Theorems.hex_97.hex_a7.Thm_P2M_PositivityTheory_LocInh__D_one_6e34c6ab4ed9
import Theorems.hex_8f.hex_07.Thm_P2M_period_ring_base_BaseC_ainf___1b57c9a1be74
import Theorems.hex_52.hex_f6.Thm_P2M_period_ring_base_BaseC_ainf___6d43ae6c9c0e
import Theorems.hex_98.hex_58.Thm_P2M_period_ring_base_base__C_mul_1004e426c6b0
import Theorems.hex_5c.hex_9b.Thm_P2M_period_ring_base_base__C_one_9de1c0032bc3
import Theorems.hex_50.hex_39.Thm_P2M_period_ring_base_base__D_mul_03accdf52239
import Theorems.hex_dc.hex_48.Thm_P2M_period_ring_base_base__D_one_ea699930699c
import Theorems.hex_c9.hex_ca.Thm_P2M_period_ring_base_base___Bst_a130d9373db6
import Theorems.hex_db.hex_fa.Thm_P2M_period_ring_base_base_____2068d16ca0c9
import Theorems.hex_0a.hex_e7.Thm_P2M_period_ring_base_base_____d7ec90cb73a3
import Theorems.hex_02.hex_8f.Thm_P2M_period_ring_base_base___cont_1814ece2f547
import Theorems.hex_de.hex_b8.Thm_P2M_period_ring_base_base___cont_c7703b0dd858
import Theorems.hex_1f.hex_a0.Thm_P2M_period_ring_base_base___inj_ed6bf1338475
import Theorems.hex_d3.hex_75.Thm_P2M_period_ring_base_base___mul_3b371044bd4c
import Theorems.hex_30.hex_c7.Thm_P2M_period_ring_base_base___mul_d1f2a908af59
import Theorems.hex_2b.hex_20.Thm_P2M_period_ring_base_base___one_eed688c8c82e
import Theorems.hex_c3.hex_ef.Thm_P2M_period_ring_base_base___q_05c678b6772e
import Theorems.hex_91.hex_b9.Thm_P2M_period_ring_base_base___q_64eebea551f6
import Theorems.hex_1b.hex_3f.Thm_P2M_period_ring_base_base___q_976f9ebbf4e0
import Theorems.hex_9b.hex_52.Thm_P2M_period_ring_base_base___u_9061bce56ced
import Theorems.hex_f3.hex_30.Thm_P2M_period_ring_base_base_ainf___503719aa8bf5
import Theorems.hex_3b.hex_02.Thm_P2M_period_ring_base_base_ainf___f089bdf85fa8
import Theorems.hex_96.hex_c9.Thm_P2M_period_ring_base_base_fixed__60a7ba633e9a
import Theorems.hex_45.hex_ef.Thm_P2M_period_ring_base_base_plus___20da6db90534
import Theorems.hex_08.hex_d0.Thm_P2M_period_ring_base_base_th___129c9a187e84
import Theorems.hex_8d.hex_07.Thm_period_ring_base_BaseC_ainf_eig
import Theorems.hex_5f.hex_7b.Thm_period_ring_base_BaseC_ainf_plus
import Theorems.hex_68.hex_90.Thm_period_ring_base_base_ainf_eig
import Theorems.hex_51.hex_a3.Thm_period_ring_base_base_ainf_plus
import Theorems.hex_3f.hex_77.Thm_period_ring_base_base_dom
import Theorems.hex_5e.hex_cf.Thm_period_ring_base_base_fs_ker
import Theorems.hex_e9.hex_7a.Thm_period_ring_base_base_fs_surj
import Theorems.hex_df.hex_84.Thm_period_ring_base_base_no_kummer
import Theorems.hex_2e.hex_f4.Thm_period_ring_base_base_orbit
import Theorems.hex_8d.hex_55.Thm_period_ring_base_base_t_plus
import Theorems.hex_da.hex_c9.Thm_period_ring_base_base_t_unit
import Theorems.hex_42.hex_15.Thm_period_ring_base_base_th_add
import Theorems.hex_c5.hex_d8.Thm_period_ring_base_base_th_mul
import Theorems.hex_aa.hex_54.Thm_period_ring_base_base_th_q
import Theorems.hex_0c.hex_8b.Thm_period_ring_base_base_th_zero
import Theorems.hex_37.hex_56.Thm_period_ring_base_base_u_Bst
import Theorems.hex_ae.hex_b1.Thm_period_ring_base_base_val
import Theorems.hex_b3.hex_fa.Thm_period_ring_base_frobenius_period_holds
import Theorems.hex_c8.hex_f6.Thm_period_ring_base_galois_period_cyclotomic
import Theorems.hex_a1.hex_cb.Thm_period_ring_base_period_image_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
namespace period_ring_base
theorem _root_.solution : PeriodRingBase := fun l _ =>
  { dom := base_dom l
    ι_inj := base_ι_inj l
    σ_one := base_σ_one l
    σ_mul := base_σ_mul l
    σD_one := base_σD_one l
    σD_mul := base_σD_mul l
    σC_one := base_σC_one l
    σC_mul := base_σC_mul l
    φ_σ := base_φ_σ l
    ι_σ := base_ι_σ l
    φ_q := base_φ_q l
    σ_q := base_σ_q l
    ι_q := base_ι_q l
    ι_t := period_image_eq l
    t_unit := base_t_unit l
    frobenius_period := frobenius_period_holds l
    galois_t_transform := galois_period_cyclotomic l
    σ_u := base_σ_u l
    κ_mul := base_κ_mul l
    κ_cont := base_κ_cont l
    χ_cont := base_χ_cont l
    ι_Bst := base_ι_Bst l
    u_Bst := base_u_Bst l
    plus_σ := base_plus_σ l
    th_σ := base_th_σ l
    th_add := base_th_add l
    th_mul := base_th_mul l
    th_q := base_th_q l
    th_zero := base_th_zero l
    t_plus := base_t_plus l
    val := base_val l
    orbit := base_orbit l
    fs_ker := base_fs_ker l
    fs_surj := base_fs_surj l
    ainf_φ := base_ainf_φ l
    ainf_σ := base_ainf_σ l
    ainf_plus := base_ainf_plus l
    ainf_eig := base_ainf_eig l
    fixed := base_fixed' l
    no_kummer := base_no_kummer l }
end period_ring_base
