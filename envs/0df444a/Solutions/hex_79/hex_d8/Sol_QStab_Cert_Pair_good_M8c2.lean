-- Prove2me | solution 1 for QStab.Cert.Pair.good_M8c2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T22:07:58.820598+00:00
-- url     : https://prove2.me/submissions/89eca5af-2855-4e2a-b684-ff17475a43a5

import Definitions.hex_6c.hex_6e.Def_QStab_Cert_Pair_Data_M8c2_00
import Definitions.hex_fb.hex_ec.Def_QStab_Cert_Pair_Data_M8c2_01
import Definitions.hex_82.hex_7e.Def_QStab_Cert_Pair_Data_M8c2_02
import Definitions.hex_51.hex_1f.Def_QStab_Cert_Pair_Data_M8c2_03
import Definitions.hex_05.hex_a7.Def_QStab_Cert_Pair_Data_M8c2_04
import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : Good (evB2 (cqB 8)) (rootB12 8) := by
  have S := checkTree_sound (param_evB2 (cqB 8))
  exact (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves
    (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0000) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c2_0001) (S _ _ Data.M8c2_0002))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0003) (S _ _ Data.M8c2_0004)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0005) (S _ _
    Data.M8c2_0006)))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c2_0007) (S _ _ Data.M8c2_0008)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0009) (S _ _
    Data.M8c2_0010))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0011)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0012) (S _ _ Data.M8c2_0013))) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c2_0014) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0015) (S _ _ Data.M8c2_0016))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c2_0017) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0018) (good_of_halves (a :=
    0) rfl (S _ _ Data.M8c2_0019) (S _ _ Data.M8c2_0020)))) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0021) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0022) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c2_0023) (S _ _ Data.M8c2_0024))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _
    _ Data.M8c2_0025) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0026) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c2_0027) (S _ _ Data.M8c2_0028)))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0029)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0030) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0031) (S
    _ _ Data.M8c2_0032)))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M8c2_0033) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0034) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c2_0035) (S _ _ Data.M8c2_0036)))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0037)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0038) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0039) (S
    _ _ Data.M8c2_0040))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0041)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0042) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0043)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0044) (S _ _ Data.M8c2_0045))))) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0046) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0047) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0048) (S _ _ Data.M8c2_0049)) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0050) (S _ _ Data.M8c2_0051))))))))) (good_of_halves (a := 0) rfl (good_of_halves (a
    := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0052) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0053) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0054) (S _ _ Data.M8c2_0055)) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c2_0056) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0057) (S _ _ Data.M8c2_0058))))))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0059) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0060)
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0061) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0062) (S _ _ Data.M8c2_0063))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0064)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0065) (S _ _ Data.M8c2_0066))))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0067) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0068) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0069)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0070) (S _ _ Data.M8c2_0071))) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c2_0072) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0073) (S _ _ Data.M8c2_0074))))))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0075) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0076)
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0077) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0078) (S _ _ Data.M8c2_0079))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0080)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0081) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0082) (S
    _ _ Data.M8c2_0083))))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c2_0084) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0085) (good_of_halves (a :=
    0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0086) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c2_0087) (S _ _ Data.M8c2_0088))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0089)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0090) (S _ _ Data.M8c2_0091)))))) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0092) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0093) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0094) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c2_0095) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0096) (S _ _ Data.M8c2_0097))))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0098) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0099) (S _ _ Data.M8c2_0100)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0101) (S
    _ _ Data.M8c2_0102)))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0103) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0104) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0105) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0106) (S _ _ Data.M8c2_0107)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0108) (S
    _ _ Data.M8c2_0109)))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0110) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0111) (S _ _ Data.M8c2_0112)) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c2_0113) (S _ _ Data.M8c2_0114))))))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0115)
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0116) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0117) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0118) (S _ _ Data.M8c2_0119)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0120) (S _ _
    Data.M8c2_0121)))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0122) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0123) (S _ _ Data.M8c2_0124)) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c2_0125) (S _ _ Data.M8c2_0126)))))))))) (good_of_halves (a := 0) rfl (good_of_halves (a :=
    0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0127) (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c2_0128) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0129) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0130) (S _ _
    Data.M8c2_0131)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0132) (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0133) (S _ _ Data.M8c2_0134))))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0135)
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0136) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0137) (S _ _ Data.M8c2_0138))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0139)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0140) (S _ _ Data.M8c2_0141)))))))) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0142) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0143) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0144) (good_of_halves (a := 0) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M8c2_0145) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0146) (S _ _ Data.M8c2_0147)))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0148) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0149) (S
    _ _ Data.M8c2_0150))))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0151) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0152) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0153) (S
    _ _ Data.M8c2_0154))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0155) (good_of_halves (a := 0) rfl (S
    _ _ Data.M8c2_0156) (S _ _ Data.M8c2_0157))))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0158) (S _ _ Data.M8c2_0159)) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0160) (S _ _ Data.M8c2_0161)) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0162) (S _ _
    Data.M8c2_0163)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0164)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0165) (S _ _ Data.M8c2_0166))) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c2_0167) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0168) (S _ _ Data.M8c2_0169)))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0170) (S _ _ Data.M8c2_0171))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0172) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c2_0173) (S _ _ Data.M8c2_0174))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0175)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0176) (S _ _ Data.M8c2_0177)))))))) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0178) (S _ _ Data.M8c2_0179)) (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0180) (S _ _ Data.M8c2_0181)) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0182) (S _ _
    Data.M8c2_0183)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0184)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0185) (S _ _ Data.M8c2_0186))) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c2_0187) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0188) (S _ _ Data.M8c2_0189)))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0190) (S _ _ Data.M8c2_0191))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0192) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c2_0193) (S _ _ Data.M8c2_0194))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0195)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0196) (S _ _ Data.M8c2_0197)))))))))) (good_of_halves (a :=
    0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0198) (S _ _ Data.M8c2_0199)) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0200) (S _ _
    Data.M8c2_0201))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c2_0202) (S _ _ Data.M8c2_0203)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0204) (S _ _ Data.M8c2_0205)) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0206) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0207) (S
    _ _ Data.M8c2_0208))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0209) (good_of_halves (a := 0) rfl (S
    _ _ Data.M8c2_0210) (S _ _ Data.M8c2_0211))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c2_0212) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0213) (S _ _ Data.M8c2_0214)))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0215) (S _ _ Data.M8c2_0216)) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0217) (S _ _
    Data.M8c2_0218))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0219) (S _ _
    Data.M8c2_0220)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0221) (S _ _ Data.M8c2_0222)))))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0223) (S _ _ Data.M8c2_0224))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0225) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0226) (S _ _ Data.M8c2_0227)))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c2_0228) (S _ _ Data.M8c2_0229)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0230) (S _ _
    Data.M8c2_0231))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0232) (S _ _
    Data.M8c2_0233)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0234) (S _ _ Data.M8c2_0235)))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0236) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0237) (S _ _ Data.M8c2_0238)) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0239) (S _ _ Data.M8c2_0240)))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0241)
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0242) (S _ _ Data.M8c2_0243))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0244) (S _ _ Data.M8c2_0245))))))))) (good_of_halves (a :=
    1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0246) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c2_0247) (S _ _ Data.M8c2_0248))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0249) (good_of_halves (a := 0) rfl (S _ _ Data.M8c2_0250) (S
    _ _ Data.M8c2_0251))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0252) (S _ _ Data.M8c2_0253)) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0254) (S _ _ Data.M8c2_0255)) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0256) (S _ _ Data.M8c2_0257)))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0258) (S _ _ Data.M8c2_0259)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0260) (S _ _ Data.M8c2_0261)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0262) (S
    _ _ Data.M8c2_0263))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0264) (S _ _ Data.M8c2_0265)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c2_0266) (S _ _ Data.M8c2_0267)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0268) (S
    _ _ Data.M8c2_0269)))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0270) (S
    _ _ Data.M8c2_0271)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0272) (S _
    _ Data.M8c2_0273)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0274) (S _ _ Data.M8c2_0275)))))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0276) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c2_0277) (S _ _ Data.M8c2_0278))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0279) (S _ _
    Data.M8c2_0280)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0281) (S _ _
    Data.M8c2_0282)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0283) (S _ _ Data.M8c2_0284))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0285) (S _ _ Data.M8c2_0286))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0287) (S _ _ Data.M8c2_0288))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0289) (S _ _ Data.M8c2_0290))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0291) (S _ _
    Data.M8c2_0292)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0293) (S _ _
    Data.M8c2_0294)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0295) (S _ _ Data.M8c2_0296))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0297) (S _ _ Data.M8c2_0298))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0299) (S _ _ Data.M8c2_0300))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c2_0301) (S _ _ Data.M8c2_0302)))))))))))))
