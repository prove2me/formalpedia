-- Prove2me | solution 1 for QStab.Cert.Pair.good_M8c1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T22:24:11.320809+00:00
-- url     : https://prove2.me/submissions/5fd39609-b41d-4ccb-a203-eba5738b6952

import Definitions.hex_47.hex_9d.Def_QStab_Cert_Pair_Data_M8c1_00
import Definitions.hex_a9.hex_d8.Def_QStab_Cert_Pair_Data_M8c1_01
import Definitions.hex_28.hex_4e.Def_QStab_Cert_Pair_Data_M8c1_02
import Definitions.hex_c1.hex_e4.Def_QStab_Cert_Pair_Data_M8c1_03
import Definitions.hex_bc.hex_10.Def_QStab_Cert_Pair_Data_M8c1_04
import Definitions.hex_aa.hex_5e.Def_QStab_Cert_Pair_Data_M8c1_05
import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : Good (evB1 (cqB 8)) (rootB12 8) := by
  have S := checkTree_sound (param_evB1 (cqB 8))
  exact (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves
    (a := 1) rfl (S _ _ Data.M8c1_0000) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0001) (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0002) (S _ _ Data.M8c1_0003)))) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0004) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0005)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0006) (S _ _ Data.M8c1_0007))) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0008) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0009) (good_of_halves (a := 1) rfl (S
    _ _ Data.M8c1_0010) (S _ _ Data.M8c1_0011))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0012) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0013) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0014) (S _ _ Data.M8c1_0015)))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0016) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0017)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0018) (S _ _ Data.M8c1_0019))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0020) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0021) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0022) (S _ _ Data.M8c1_0023))))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0024) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0025) (S _ _ Data.M8c1_0026)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0027) (S
    _ _ Data.M8c1_0028))))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0029)
    (S _ _ Data.M8c1_0030)) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0031) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0032) (S _ _ Data.M8c1_0033)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0034) (S _ _
    Data.M8c1_0035)))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0036) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0037) (S _ _ Data.M8c1_0038)) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0039) (S _ _ Data.M8c1_0040))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0041) (S _ _ Data.M8c1_0042)) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0043) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0044) (S _ _ Data.M8c1_0045))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0046)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0047) (S _ _ Data.M8c1_0048))))) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0049) (S _ _ Data.M8c1_0050)) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0051) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0052) (S _ _ Data.M8c1_0053))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0054)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0055) (S _ _ Data.M8c1_0056)))))))))) (good_of_halves (a :=
    0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0057) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0058) (S _ _ Data.M8c1_0059)))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0060) (S _ _ Data.M8c1_0061)) (good_of_halves (a := 0) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0062) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0063) (S _ _
    Data.M8c1_0064))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0065) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0066) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0067) (S _ _ Data.M8c1_0068))))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0069) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c1_0070) (S _ _ Data.M8c1_0071))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0072) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0073) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c1_0074) (S _ _ Data.M8c1_0075)))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0076)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0077) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0078) (S
    _ _ Data.M8c1_0079))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M8c1_0080) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0081) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c1_0082) (S _ _ Data.M8c1_0083)))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0084) (S _ _ Data.M8c1_0085)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0086)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0087) (S _ _ Data.M8c1_0088))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0089) (S _ _
    Data.M8c1_0090)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0091) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c1_0092) (S _ _ Data.M8c1_0093)))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0094) (S _ _ Data.M8c1_0095)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0096)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0097) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0098) (S
    _ _ Data.M8c1_0099))))))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0100) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0101) (S _ _
    Data.M8c1_0102)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0103) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c1_0104) (S _ _ Data.M8c1_0105))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0106) (S _ _ Data.M8c1_0107)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0108)
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0109) (S _ _ Data.M8c1_0110))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0111) (S _ _ Data.M8c1_0112))))) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0113) (S _ _ Data.M8c1_0114)) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0115) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0116) (S _ _ Data.M8c1_0117)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0118) (S _ _
    Data.M8c1_0119)))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0120) (S _ _ Data.M8c1_0121)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0122)
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0123) (S _ _ Data.M8c1_0124))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0125) (S _ _ Data.M8c1_0126))))) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0127) (S _ _ Data.M8c1_0128)) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0129) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0130) (S _ _ Data.M8c1_0131)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0132) (S _ _
    Data.M8c1_0133))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0134) (S _ _ Data.M8c1_0135)) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0136) (S _ _ Data.M8c1_0137)) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0138) (S _ _ Data.M8c1_0139)) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0140) (S _ _ Data.M8c1_0141))))) (good_of_halves (a := 1) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M8c1_0142) (S _ _ Data.M8c1_0143)) (good_of_halves (a := 1) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M8c1_0144) (S _ _ Data.M8c1_0145)) (good_of_halves (a := 0) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M8c1_0146) (S _ _ Data.M8c1_0147)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0148)
    (S _ _ Data.M8c1_0149)))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0150) (S _ _ Data.M8c1_0151)) (good_of_halves (a := 1) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0152) (S _ _ Data.M8c1_0153)) (good_of_halves (a := 0) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0154) (S _ _ Data.M8c1_0155)) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0156) (S _ _ Data.M8c1_0157))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0158) (S _ _ Data.M8c1_0159)) (S _ _ Data.M8c1_0160))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0161) (S _ _ Data.M8c1_0162))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0163) (S _ _ Data.M8c1_0164))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0165) (S _ _ Data.M8c1_0166)))))))))) (good_of_halves (a :=
    0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0167) (good_of_halves (a
    := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0168) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c1_0169) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0170) (S _ _ Data.M8c1_0171))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0172) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c1_0173) (S _ _ Data.M8c1_0174))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0175)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0176) (S _ _ Data.M8c1_0177)))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves
    (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0178) (S _ _ Data.M8c1_0179)) (S _ _
    Data.M8c1_0180)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0181) (S _ _
    Data.M8c1_0182)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0183) (S _ _
    Data.M8c1_0184)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0185) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0186) (S _ _ Data.M8c1_0187)))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0188) (S _ _ Data.M8c1_0189)) (S _ _ Data.M8c1_0190))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0191) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0192) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0193) (S _ _ Data.M8c1_0194))))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0195) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0196)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0197) (S _ _ Data.M8c1_0198))))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 0) rfl (S _ _
    Data.M8c1_0199) (S _ _ Data.M8c1_0200)) (S _ _ Data.M8c1_0201)) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0202) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0203)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0204) (S _ _ Data.M8c1_0205)))) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0206) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0207) (good_of_halves (a := 1) rfl (S
    _ _ Data.M8c1_0208) (S _ _ Data.M8c1_0209)))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0210) (S _ _ Data.M8c1_0211)) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0212) (S _ _ Data.M8c1_0213))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0214) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0215) (good_of_halves (a := 1) rfl (S
    _ _ Data.M8c1_0216) (S _ _ Data.M8c1_0217)))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0218)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0219) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0220) (S
    _ _ Data.M8c1_0221)))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a :=
    0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0222) (S _ _
    Data.M8c1_0223)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0224) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0225) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0226) (S _ _ Data.M8c1_0227)))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0228) (S _ _ Data.M8c1_0229))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0230) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0231)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0232) (S _ _ Data.M8c1_0233)))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0234) (S _ _
    Data.M8c1_0235)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0236) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0237) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0238) (S _ _ Data.M8c1_0239)))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0240) (S _ _ Data.M8c1_0241))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0242) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0243)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0244) (S _ _ Data.M8c1_0245))))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0246) (S _ _ Data.M8c1_0247)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0248)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0249) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0250) (S
    _ _ Data.M8c1_0251))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0252)
    (S _ _ Data.M8c1_0253)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0254) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0255) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0256) (S _ _ Data.M8c1_0257))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0258) (S _ _ Data.M8c1_0259)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0260)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0261) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0262) (S
    _ _ Data.M8c1_0263))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0264)
    (S _ _ Data.M8c1_0265)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0266) (good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0267) (S _ _ Data.M8c1_0268)) (good_of_halves (a := 0) rfl
    (S _ _ Data.M8c1_0269) (S _ _ Data.M8c1_0270)))))))))) (good_of_halves (a := 1) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M8c1_0271) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0272) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0273) (S _ _ Data.M8c1_0274)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0275) (S _ _
    Data.M8c1_0276)))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0277) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0278) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0279) (S
    _ _ Data.M8c1_0280))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0281) (good_of_halves (a := 0) rfl (S
    _ _ Data.M8c1_0282) (S _ _ Data.M8c1_0283)))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0284) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0285)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0286) (S _ _ Data.M8c1_0287))) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0288) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0289) (S _ _ Data.M8c1_0290)))))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0291) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0292) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0293) (S _ _ Data.M8c1_0294)))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0295) (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0296) (S
    _ _ Data.M8c1_0297)))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a :=
    0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0298) (S _ _ Data.M8c1_0299)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0300)
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0301) (S _ _ Data.M8c1_0302))
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0303) (S _ _ Data.M8c1_0304))))) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0305) (S _ _ Data.M8c1_0306)) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0307) (S _ _ Data.M8c1_0308)) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0309) (S _ _ Data.M8c1_0310)) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c1_0311) (S _ _ Data.M8c1_0312)))))) (good_of_halves (a := 0) rfl (good_of_halves (a :=
    1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0313) (S _ _ Data.M8c1_0314)) (good_of_halves (a :=
    1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0315) (S _ _ Data.M8c1_0316)) (good_of_halves (a :=
    1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0317) (S _ _ Data.M8c1_0318)) (good_of_halves (a :=
    0) rfl (S _ _ Data.M8c1_0319) (S _ _ Data.M8c1_0320))))) (good_of_halves (a := 1) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0321) (S _ _ Data.M8c1_0322)) (good_of_halves (a := 1) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0323) (S _ _ Data.M8c1_0324)) (good_of_halves (a := 1) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0325) (S _ _ Data.M8c1_0326)) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c1_0327) (S _ _ Data.M8c1_0328))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0329) (S _ _ Data.M8c1_0330))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0331) (S _ _ Data.M8c1_0332))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0333) (S _ _ Data.M8c1_0334))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0335) (S _ _ Data.M8c1_0336))))) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0337) (S _ _ Data.M8c1_0338)) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0339) (S _ _ Data.M8c1_0340)) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0341) (S _ _ Data.M8c1_0342)) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0343) (S _ _ Data.M8c1_0344)))))) (good_of_halves (a := 0) rfl (good_of_halves (a :=
    1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0345) (S _ _ Data.M8c1_0346)) (good_of_halves (a :=
    1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0347) (S _ _ Data.M8c1_0348)) (good_of_halves (a :=
    1) rfl (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0349) (S _ _ Data.M8c1_0350)) (good_of_halves (a :=
    1) rfl (S _ _ Data.M8c1_0351) (S _ _ Data.M8c1_0352))))) (good_of_halves (a := 1) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0353) (S _ _ Data.M8c1_0354)) (good_of_halves (a := 1) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c1_0355) (S _ _ Data.M8c1_0356)) (good_of_halves (a := 1) rfl (good_of_halves (a
    := 0) rfl (S _ _ Data.M8c1_0357) (S _ _ Data.M8c1_0358)) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0359) (S _ _ Data.M8c1_0360)))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0361) (S _ _ Data.M8c1_0362)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0363) (S _ _ Data.M8c1_0364)) (good_of_halves (a := 1) rfl (good_of_halves (a := 0) rfl (S _ _
    Data.M8c1_0365) (S _ _ Data.M8c1_0366)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0367) (S _ _
    Data.M8c1_0368))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0369) (S _
    _ Data.M8c1_0370)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0371) (S _ _
    Data.M8c1_0372)) (good_of_halves (a := 1) rfl (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0373) (S _ _
    Data.M8c1_0374)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0375) (S _ _ Data.M8c1_0376))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0377) (S _ _ Data.M8c1_0378)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c1_0379) (S _ _ Data.M8c1_0380)) (good_of_halves (a := 1) rfl (good_of_halves (a := 0) rfl (S _ _
    Data.M8c1_0381) (S _ _ Data.M8c1_0382)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0383) (S _ _
    Data.M8c1_0384))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0385) (S _
    _ Data.M8c1_0386)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0387)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0388) (S _ _ Data.M8c1_0389))) (good_of_halves (a := 1) rfl
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0390) (S _ _ Data.M8c1_0391)) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0392) (S _ _ Data.M8c1_0393))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0394) (S _ _
    Data.M8c1_0395)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0396)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0397) (S _ _ Data.M8c1_0398))) (good_of_halves (a := 1) rfl
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0399) (S _ _ Data.M8c1_0400)) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0401) (S _ _ Data.M8c1_0402))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0403) (S _ _ Data.M8c1_0404)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0405) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0406) (S _ _ Data.M8c1_0407)))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0408) (S _ _ Data.M8c1_0409))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0410) (S _ _ Data.M8c1_0411)))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0412) (S _ _
    Data.M8c1_0413)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0414)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0415) (S _ _ Data.M8c1_0416))) (good_of_halves (a := 1) rfl
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0417) (S _ _ Data.M8c1_0418)) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c1_0419) (S _ _ Data.M8c1_0420))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0421) (S _ _ Data.M8c1_0422)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c1_0423) (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0424) (S _ _ Data.M8c1_0425)))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 0) rfl (S _ _ Data.M8c1_0426) (S _ _ Data.M8c1_0427))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c1_0428) (S _ _ Data.M8c1_0429)))))))))))))
